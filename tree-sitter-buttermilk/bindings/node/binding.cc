#include <napi.h>

struct TSLanguage;
extern "C" const TSLanguage *tree_sitter_buttermilk();

// The Node Tree-sitter runtime identifies language externals with this type tag.
const napi_type_tag LANGUAGE_TYPE_TAG = {
    0x8AF2E5212AD58ABF, 0xD5006CAD83ABBA16
};

Napi::Object Init(Napi::Env env, Napi::Object exports) {
    const auto *language = tree_sitter_buttermilk();
    auto external = Napi::External<TSLanguage>::New(env, const_cast<TSLanguage *>(language));
    external.TypeTag(&LANGUAGE_TYPE_TAG);
    exports["language"] = external;
    return exports;
}

NODE_API_MODULE(tree_sitter_buttermilk_binding, Init)
