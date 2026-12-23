# Platform types

**Status:** Decided

A framework has types of its own, such as an HTTP request and response: Node's
`IncomingMessage` and `ServerResponse`, Go's `*http.Request` and
`http.ResponseWriter`, Java's `HttpExchange`. Each framework has different ones.
Buttermilk names none of them. It declares the properties it uses, and the agent
maps them onto the framework it picked.

There are three kinds of thing a program declares:

| Kind | Who writes it | Example |
| ---- | ------------- | ------- |
| A declared type | Buttermilk, transpiled as it is | `type Point: (x: Meters, y: Meters)` |
| A contract | Buttermilk declares its operations; an agent implements them | `Console.print` |
| A platform type | The framework has it; Buttermilk declares the properties it uses, and an agent maps them to the framework's type | `Response` with `status` and `body` |

## Direction

A platform type is declared in a platform ([Platforms](./platforms)). It comes in,
goes out, or both, and the declaration says which:

```bm
type Status: int
type Body: string

platform Http {
  in type Request: (body: Body)

  out type Response: (status: Status, body: Body)
}

entry fn echo(request: Request): Response {
  return (status = 200, body = request.body)
}
```

| Direction | Made by | Its parts are read by | A part nothing in Buttermilk reads |
| --------- | ------- | --------------------- | ---------------------------------- |
| `in` | The framework only (B2) | Buttermilk | Unused (U3): declare only what is read |
| `out` | Buttermilk | The framework | Read, by the framework |
| `in out` | Either | Either | Read, by the framework |

## Using one

In Buttermilk a platform type is used as a declared type with parts is: made by
writing its parts, `(status = 200, body = "hello")`, and read by naming them,
`request.body`. Only its declaration says it is the framework's.

## Platform choices

A platform type can have choices in any direction. The direction determines
where the tag can come from and who reads its fields.

| Direction | Source of each tag (U2) | Who can read its fields (U3) |
| --------- | ----------------------- | ---------------------------- |
| `in` | The framework supplies each tag | Buttermilk |
| `out` | Buttermilk needs a source for each tag | The framework |
| `in out` | The framework can supply each tag, and Buttermilk can also construct it | Either |

Buttermilk can receive or pass on an `in` choice. Only the framework
constructs it, except that tests can construct examples of incoming values.
This rule applies both to a bare tag and to a tag with fields. An `in out`
choice can be received and constructed in the same program.

A match on any choice covers every declared tag. Reading one tag's field
does not count as reading the fields of another tag. An ordinary declared
choice needs a source for each tag, and its fields are read by the program or
by the caller of an entry point that returns it ([Unused](./effects#unused)).

```bm
type Body: string
op Body: ==

platform Http {
  out type Reply: missing | found(body: Body)
}

entry fn reply(body: Body): Reply {
  return if body == "" {
    missing
  } else {
    found(body = body)
  }
}
```

The conformance example `platform_choices.bm` exercises entry inputs, platform
call results, and bidirectional choices.

## Rules

| ID | Rule |
| -- | ---- |
| B2 | Buttermilk does not make a value of an `in` type |

A platform type's name follows a type's (T3, T4), and so do its parts (T5, T6,
T10). A platform type nothing uses is unused (U1).

In each target, `generated/` writes a platform type as plain data, Buttermilk's
view of it; the agent writes the conversions between it and the framework's type
in `agent/` ([Generated and agent code](../targets/#generated-and-agent-code)).
