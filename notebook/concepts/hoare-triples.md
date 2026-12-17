# Hoare triples

**Status:** Proposed

If a withdrawal is positive and the account has enough money, subtracting the
withdrawal leaves a nonnegative balance.

A **Hoare triple** writes a claim like this in three parts.

$$
\{P\}\; C \;\{Q\}
$$

| Part | In the withdrawal | In a proposed [function contract](../reference/verification) |
| --- | --- | --- |
| $P$, the precondition | $0 < a \le b$ | `requires` says what the caller must establish |
| $C$, the computation | Return $b - a$ | The function body |
| $Q$, the postcondition | $\mathit{result} \ge 0$ | `ensures` says what the function must guarantee |

Here $b$ is the balance and $a$ is the amount withdrawn. Since $a \le b$,
subtracting $a$ from both sides gives $0 \le b - a$. That argument covers
every permitted withdrawal.

## What did we actually establish?

Returning the original balance would also satisfy this triple. The balance
would still be nonnegative, even though no money had been withdrawn.

To say that the function deducted exactly the requested amount, we can add
a second condition to $Q$.

$$
\mathit{result} + a = b
$$

This is why a postcondition can refer to both the inputs and the result.

The usual reading of a Hoare triple is **partial correctness**. Whenever $P$
holds before $C$ runs and $C$ finishes normally, $Q$ holds afterwards.
Proving that $C$ always finishes as well gives **total correctness**.
See [Hoare Logic, Part I in Software Foundations](https://softwarefoundations.cis.upenn.edu/plf-current/Hoare.html).
