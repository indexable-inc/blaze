#include "export_graph.h"

#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Internal Constants & Helpers (strict ISO C99, zero ULL, zero POSIX)
 * ========================================================================= */

typedef uint32_t EgStrId;

#define EG_STR_NONE          ((EgStrId)0xFFFFFFFFu)
#define EG_ITEM_NONE         ((uint32_t)0xFFFFFFFFu)
#define EG_SLOT_NONE         ((uint32_t)0xFFFFFFFFu)
#define EG_SYNTH_DEF_BASE    UINT64_C(0x8000000000000000)
#define EG_FNV_OFFSET_BASIS  UINT64_C(14695981039346656037)
#define EG_FNV_PRIME         UINT64_C(1099511628211)
#define EG_MAX_USE_DEPTH     32u
#define EG_MAX_CLEAN_ROUNDS  128u
#define EG_MAX_TOTAL_ROUNDS  512u

static uint64_t eg_hash_bytes(const char *s, size_t len) {
    uint64_t h = EG_FNV_OFFSET_BASIS;
    size_t i;
    for (i = 0u; i < len; ++i) {
        h ^= (uint64_t)(unsigned char)s[i];
        h *= EG_FNV_PRIME;
    }
    return h;
}

static uint64_t eg_hash_slot_key(EgStrId name_id, uint8_t ns) {
    uint64_t k = ((uint64_t)name_id << 3u) | (uint64_t)(ns & 7u);
    k ^= k >> 33u;
    k *= UINT64_C(0xff51afd7ed558ccd);
    k ^= k >> 33u;
    k *= UINT64_C(0xc4ceb9fe1a85ec53);
    k ^= k >> 33u;
    return k;
}

static char *eg_strndup_c99(const char *s, size_t len) {
    char *copy;
    if (len == SIZE_MAX) {
        return NULL;
    }
    copy = (char *)malloc(len + 1u);
    if (copy == NULL) {
        return NULL;
    }
    if (len > 0u) {
        memcpy(copy, s, len);
    }
    copy[len] = '\0';
    return copy;
}

static bool eg_is_ident_start(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

static bool eg_is_ident_cont(char c) {
    return eg_is_ident_start(c) || (c >= '0' && c <= '9');
}

static bool eg_is_space(char c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f' || c == '\v';
}

/* =========================================================================
 * String Interner (O(1) lookup, const-safe find)
 * ========================================================================= */

typedef struct EgIntern {
    char **strs;
    uint32_t *lens;
    uint64_t *hashes;
    uint32_t count;
    size_t cap;
    uint32_t *buckets;
    size_t bucket_cap;
} EgIntern;

static bool eg_intern_init(EgIntern *it) {
    size_t i;
    memset(it, 0, sizeof(*it));
    it->bucket_cap = 64u;
    it->buckets = (uint32_t *)malloc(it->bucket_cap * sizeof(uint32_t));
    if (it->buckets == NULL) {
        it->bucket_cap = 0u;
        return false;
    }
    for (i = 0u; i < it->bucket_cap; ++i) {
        it->buckets[i] = EG_STR_NONE;
    }
    return true;
}

static void eg_intern_free(EgIntern *it) {
    uint32_t i;
    if (it->strs != NULL) {
        for (i = 0u; i < it->count; ++i) {
            free(it->strs[i]);
        }
        free(it->strs);
    }
    free(it->lens);
    free(it->hashes);
    free(it->buckets);
    memset(it, 0, sizeof(*it));
}

static bool eg_intern_rehash(EgIntern *it, size_t new_cap) {
    uint32_t *nb;
    size_t i;
    size_t mask;
    if (new_cap == 0u || (new_cap & (new_cap - 1u)) != 0u) {
        return false;
    }
    if (new_cap > SIZE_MAX / sizeof(uint32_t)) {
        return false;
    }
    nb = (uint32_t *)malloc(new_cap * sizeof(uint32_t));
    if (nb == NULL) {
        return false;
    }
    for (i = 0u; i < new_cap; ++i) {
        nb[i] = EG_STR_NONE;
    }
    mask = new_cap - 1u;
    for (i = 0u; i < (size_t)it->count; ++i) {
        size_t pos = (size_t)(it->hashes[i] & (uint64_t)mask);
        while (nb[pos] != EG_STR_NONE) {
            pos = (pos + 1u) & mask;
        }
        nb[pos] = (uint32_t)i;
    }
    free(it->buckets);
    it->buckets = nb;
    it->bucket_cap = new_cap;
    return true;
}

static EgStrId eg_intern_find(const EgIntern *it, const char *s, size_t len) {
    uint64_t h;
    size_t mask;
    size_t pos;
    if (s == NULL || it->bucket_cap == 0u) {
        return EG_STR_NONE;
    }
    h = eg_hash_bytes(s, len);
    mask = it->bucket_cap - 1u;
    pos = (size_t)(h & (uint64_t)mask);
    for (;;) {
        uint32_t id = it->buckets[pos];
        if (id == EG_STR_NONE) {
            return EG_STR_NONE;
        }
        if (it->hashes[id] == h && (size_t)it->lens[id] == len &&
            (len == 0u || memcmp(it->strs[id], s, len) == 0)) {
            return id;
        }
        pos = (pos + 1u) & mask;
    }
}

static EgStrId eg_intern_add(EgIntern *it, const char *s, size_t len) {
    uint64_t h;
    size_t mask;
    size_t pos;
    char *copy;
    uint32_t id;

    if (s == NULL || len > UINT32_MAX - 1u) {
        return EG_STR_NONE;
    }
    if (it->count == UINT32_MAX - 1u) {
        return EG_STR_NONE;
    }

    if ((size_t)it->count + 1u >= it->bucket_cap / 2u) {
        size_t next_bcap = it->bucket_cap == 0u ? 64u : it->bucket_cap * 2u;
        if (!eg_intern_rehash(it, next_bcap)) {
            return EG_STR_NONE;
        }
    }

    h = eg_hash_bytes(s, len);
    mask = it->bucket_cap - 1u;
    pos = (size_t)(h & (uint64_t)mask);
    for (;;) {
        uint32_t existing = it->buckets[pos];
        if (existing == EG_STR_NONE) {
            break;
        }
        if (it->hashes[existing] == h && (size_t)it->lens[existing] == len &&
            (len == 0u || memcmp(it->strs[existing], s, len) == 0)) {
            return existing;
        }
        pos = (pos + 1u) & mask;
    }

    if (it->count == it->cap) {
        size_t next_cap = it->cap == 0u ? 32u : it->cap * 2u;
        char **ns;
        uint32_t *nl;
        uint64_t *nh;
        if (next_cap < it->cap || next_cap > SIZE_MAX / sizeof(*ns) ||
            next_cap > SIZE_MAX / sizeof(*nh)) {
            return EG_STR_NONE;
        }
        ns = (char **)realloc(it->strs, next_cap * sizeof(char *));
        if (ns == NULL) {
            return EG_STR_NONE;
        }
        it->strs = ns;
        nl = (uint32_t *)realloc(it->lens, next_cap * sizeof(uint32_t));
        if (nl == NULL) {
            return EG_STR_NONE;
        }
        it->lens = nl;
        nh = (uint64_t *)realloc(it->hashes, next_cap * sizeof(uint64_t));
        if (nh == NULL) {
            return EG_STR_NONE;
        }
        it->hashes = nh;
        it->cap = next_cap;
    }

    copy = eg_strndup_c99(s, len);
    if (copy == NULL) {
        return EG_STR_NONE;
    }

    id = it->count;
    it->strs[id] = copy;
    it->lens[id] = (uint32_t)len;
    it->hashes[id] = h;
    it->count += 1u;
    it->buckets[pos] = id;
    return id;
}

static EgStrId eg_intern_cstr(EgIntern *it, const char *s) {
    if (s == NULL) {
        return EG_STR_NONE;
    }
    return eg_intern_add(it, s, strlen(s));
}

static const char *eg_str_get(const EgIntern *it, EgStrId id) {
    if (id == EG_STR_NONE || id >= it->count) {
        return NULL;
    }
    return it->strs[id];
}

/* =========================================================================
 * Graph Core Structures
 * ========================================================================= */

typedef struct EgVisScope {
    MbVis kind;
    MbModId scope_mod; /* MB_MOD_NONE iff kind == MB_VIS_PUB */
} EgVisScope;

typedef struct EgCand {
    MbDefId def_id;
    uint32_t item_idx;
    EgVisScope vis;
} EgCand;

typedef struct EgLayer {
    EgCand inline_cands[2];
    EgCand *extra_cands; /* NULL when cap <= 2; otherwise owns [0..extra_cap) */
    size_t count;
    size_t extra_cap;
} EgLayer;

typedef struct EgDirectSlot {
    EgStrId name_id;
    uint8_t ns;
    EgLayer direct;
} EgDirectSlot;

typedef struct EgDirectTable {
    EgDirectSlot *slots;
    size_t count;
    size_t cap;
    uint32_t *buckets;
    size_t bucket_cap;
} EgDirectTable;

typedef struct EgImportSlot {
    EgStrId name_id;
    uint8_t ns;
    EgLayer explicit_use;
    EgLayer glob_use;
} EgImportSlot;

typedef struct EgImportTable {
    EgImportSlot *slots;
    size_t count;
    size_t cap;
    uint32_t *buckets;
    size_t bucket_cap;
    uint32_t *unnamed_traits; /* sorted deduplicated item indices (by def_id) */
    size_t unnamed_count;
    size_t unnamed_cap;
} EgImportTable;

typedef struct EgExternBinding {
    EgStrId alias_id;
    MbCrateId target_crate;
} EgExternBinding;

typedef struct EgCrate {
    MbCrateId id;
    EgStrId name_id;
    MbModId root_mod;
    EgExternBinding *externs;
    size_t extern_count;
    size_t extern_cap;
} EgCrate;

typedef struct EgMod {
    MbModId id;
    MbCrateId crate_id;
    MbModId parent_mod;
    uint32_t depth;
    EgStrId name_id;
    uint32_t self_item_idx; /* EG_ITEM_NONE for internal enum scopes */
    bool is_enum_scope;
    EgVisScope own_vis;
} EgMod;

typedef struct EgItem {
    MbDefId def_id;
    MbCrateId crate_id;
    MbModId owner_mod;
    MbModId target_mod; /* Module or enum scope if applicable, else MB_MOD_NONE */
    MbSymKind kind;
    uint8_t ns_mask;
    MbVis vis;
    EgStrId name_id;
    EgStrId c_symbol_id;
} EgItem;

typedef enum EgUseKind {
    EG_USE_ITEM = 0,
    EG_USE_SELF = 1,
    EG_USE_GLOB = 2
} EgUseKind;

typedef struct EgUse {
    MbModId in_mod;
    MbVis vis;
    EgUseKind kind;
    bool leading_colon;
    EgStrId *segs;
    size_t seg_count;
    EgStrId alias_id; /* EG_STR_NONE for EG_USE_GLOB */
} EgUse;

struct MbExportGraphImpl {
    EgIntern intern;
    EgStrId kw_crate;
    EgStrId kw_self;
    EgStrId kw_super;
    EgStrId kw_underscore;

    EgCrate *crates;
    size_t crate_count;
    size_t crate_cap;

    EgMod *mods;
    EgDirectTable *direct_tables;
    EgImportTable *import_tables;
    size_t mod_count;
    size_t mod_cap;

    EgItem *items;
    size_t item_count;
    size_t item_cap;

    EgUse *uses;
    size_t use_count;
    size_t use_cap;

    uint64_t next_synth_def;
};

/* =========================================================================
 * Visibility Lattice Operations
 * ========================================================================= */

static bool eg_is_ancestor_or_eq(const MbExportGraphImpl *g, MbModId ancestor, MbModId descendant) {
    uint32_t anc_depth;
    MbModId cur;
    if (ancestor == MB_MOD_NONE || descendant == MB_MOD_NONE) {
        return false;
    }
    if ((size_t)ancestor >= g->mod_count || (size_t)descendant >= g->mod_count) {
        return false;
    }
    if (g->mods[ancestor].crate_id != g->mods[descendant].crate_id) {
        return false;
    }
    anc_depth = g->mods[ancestor].depth;
    if (g->mods[descendant].depth < anc_depth) {
        return false;
    }
    cur = descendant;
    while (cur != MB_MOD_NONE && g->mods[cur].depth > anc_depth) {
        cur = g->mods[cur].parent_mod;
    }
    return cur == ancestor;
}

static EgVisScope eg_make_vis_scope(const MbExportGraphImpl *g, MbModId owner_mod, MbVis vis) {
    EgVisScope vs;
    vs.kind = vis;
    if (vis == MB_VIS_PUB) {
        vs.scope_mod = MB_MOD_NONE;
        return vs;
    }
    if (vis == MB_VIS_PUB_CRATE) {
        MbCrateId cid = g->mods[owner_mod].crate_id;
        vs.scope_mod = g->crates[cid].root_mod;
        return vs;
    }
    if (vis == MB_VIS_PUB_SUPER) {
        MbModId parent = g->mods[owner_mod].parent_mod;
        vs.scope_mod = (parent != MB_MOD_NONE) ? parent : owner_mod;
        return vs;
    }
    vs.scope_mod = owner_mod;
    return vs;
}

static bool eg_vis_allows(const MbExportGraphImpl *g, EgVisScope vs, MbModId viewer_mod) {
    if (vs.kind == MB_VIS_PUB) {
        return true;
    }
    return eg_is_ancestor_or_eq(g, vs.scope_mod, viewer_mod);
}

static EgVisScope eg_vis_min(const MbExportGraphImpl *g, EgVisScope a, EgVisScope b) {
    if (a.kind == MB_VIS_PUB) {
        return b;
    }
    if (b.kind == MB_VIS_PUB) {
        return a;
    }
    if (g->mods[a.scope_mod].depth >= g->mods[b.scope_mod].depth) {
        return a;
    }
    return b;
}

static EgVisScope eg_vis_max(const MbExportGraphImpl *g, EgVisScope a, EgVisScope b) {
    if (a.kind == MB_VIS_PUB || b.kind == MB_VIS_PUB) {
        EgVisScope pub_vs;
        pub_vs.kind = MB_VIS_PUB;
        pub_vs.scope_mod = MB_MOD_NONE;
        return pub_vs;
    }
    if (g->mods[a.scope_mod].depth <= g->mods[b.scope_mod].depth) {
        return a;
    }
    return b;
}

static bool eg_vis_eq(EgVisScope a, EgVisScope b) {
    if (a.kind == MB_VIS_PUB && b.kind == MB_VIS_PUB) {
        return true;
    }
    if (a.kind == MB_VIS_PUB || b.kind == MB_VIS_PUB) {
        return false;
    }
    return a.scope_mod == b.scope_mod;
}

/* =========================================================================
 * Candidate Layer Operations (sorted by def_id, diamond dedup)
 * ========================================================================= */

static void eg_layer_init(EgLayer *l) {
    memset(l, 0, sizeof(*l));
}

static void eg_layer_free(EgLayer *l) {
    free(l->extra_cands);
    memset(l, 0, sizeof(*l));
}

static const EgCand *eg_layer_data_const(const EgLayer *l) {
    return l->extra_cands != NULL ? l->extra_cands : l->inline_cands;
}

static EgCand *eg_layer_data(EgLayer *l) {
    return l->extra_cands != NULL ? l->extra_cands : l->inline_cands;
}

static bool eg_layer_reserve_one(EgLayer *l) {
    if (l->extra_cands == NULL) {
        if (l->count >= 2u) {
            EgCand *buf = (EgCand *)malloc(4u * sizeof(EgCand));
            if (buf == NULL) {
                return false;
            }
            memcpy(buf, l->inline_cands, l->count * sizeof(EgCand));
            l->extra_cands = buf;
            l->extra_cap = 4u;
        }
    } else if (l->count == l->extra_cap) {
        size_t next_cap = l->extra_cap * 2u;
        EgCand *nb;
        if (next_cap < l->extra_cap || next_cap > SIZE_MAX / sizeof(EgCand)) {
            return false;
        }
        nb = (EgCand *)realloc(l->extra_cands, next_cap * sizeof(EgCand));
        if (nb == NULL) {
            return false;
        }
        l->extra_cands = nb;
        l->extra_cap = next_cap;
    }
    return true;
}

static bool eg_layer_insert(
    const MbExportGraphImpl *g,
    EgLayer *l,
    MbDefId def_id,
    uint32_t item_idx,
    EgVisScope vis
) {
    EgCand *arr = eg_layer_data(l);
    size_t i;
    size_t ins_pos = l->count;

    for (i = 0u; i < l->count; ++i) {
        if (arr[i].def_id == def_id) {
            arr[i].vis = eg_vis_max(g, arr[i].vis, vis);
            return true;
        }
        if (arr[i].def_id > def_id) {
            ins_pos = i;
            break;
        }
    }

    if (!eg_layer_reserve_one(l)) {
        return false;
    }
    arr = eg_layer_data(l);
    if (ins_pos < l->count) {
        memmove(arr + ins_pos + 1u, arr + ins_pos, (l->count - ins_pos) * sizeof(EgCand));
    }
    arr[ins_pos].def_id = def_id;
    arr[ins_pos].item_idx = item_idx;
    arr[ins_pos].vis = vis;
    l->count += 1u;
    return true;
}

static bool eg_layer_eq(const EgLayer *a, const EgLayer *b) {
    const EgCand *da;
    const EgCand *db;
    size_t i;
    if (a->count != b->count) {
        return false;
    }
    da = eg_layer_data_const(a);
    db = eg_layer_data_const(b);
    for (i = 0u; i < a->count; ++i) {
        if (da[i].def_id != db[i].def_id ||
            da[i].item_idx != db[i].item_idx ||
            !eg_vis_eq(da[i].vis, db[i].vis)) {
            return false;
        }
    }
    return true;
}

/* =========================================================================
 * Direct & Import Scope Tables (O(1) open-addressed index + dense slots)
 * ========================================================================= */

static void eg_direct_table_init(EgDirectTable *t) {
    memset(t, 0, sizeof(*t));
}

static void eg_direct_table_free(EgDirectTable *t) {
    size_t i;
    for (i = 0u; i < t->count; ++i) {
        eg_layer_free(&t->slots[i].direct);
    }
    free(t->slots);
    free(t->buckets);
    memset(t, 0, sizeof(*t));
}

static bool eg_direct_table_rehash(EgDirectTable *t, size_t new_cap) {
    uint32_t *nb;
    size_t i;
    size_t mask;
    if (new_cap > SIZE_MAX / sizeof(uint32_t)) {
        return false;
    }
    nb = (uint32_t *)malloc(new_cap * sizeof(uint32_t));
    if (nb == NULL) {
        return false;
    }
    for (i = 0u; i < new_cap; ++i) {
        nb[i] = EG_SLOT_NONE;
    }
    mask = new_cap - 1u;
    for (i = 0u; i < t->count; ++i) {
        uint64_t h = eg_hash_slot_key(t->slots[i].name_id, t->slots[i].ns);
        size_t pos = (size_t)(h & (uint64_t)mask);
        while (nb[pos] != EG_SLOT_NONE) {
            pos = (pos + 1u) & mask;
        }
        nb[pos] = (uint32_t)i;
    }
    free(t->buckets);
    t->buckets = nb;
    t->bucket_cap = new_cap;
    return true;
}

static const EgDirectSlot *eg_direct_table_find(
    const EgDirectTable *t,
    EgStrId name_id,
    uint8_t ns
) {
    uint64_t h;
    size_t mask;
    size_t pos;
    if (t->bucket_cap == 0u || t->count == 0u) {
        return NULL;
    }
    h = eg_hash_slot_key(name_id, ns);
    mask = t->bucket_cap - 1u;
    pos = (size_t)(h & (uint64_t)mask);
    for (;;) {
        uint32_t idx = t->buckets[pos];
        if (idx == EG_SLOT_NONE) {
            return NULL;
        }
        if (t->slots[idx].name_id == name_id && t->slots[idx].ns == ns) {
            return &t->slots[idx];
        }
        pos = (pos + 1u) & mask;
    }
}

static EgDirectSlot *eg_direct_table_get_or_add(
    EgDirectTable *t,
    EgStrId name_id,
    uint8_t ns
) {
    uint64_t h;
    size_t mask;
    size_t pos;
    uint32_t idx;

    if (t->count + 1u >= t->bucket_cap / 2u) {
        size_t next_bcap = t->bucket_cap == 0u ? 16u : t->bucket_cap * 2u;
        if (!eg_direct_table_rehash(t, next_bcap)) {
            return NULL;
        }
    }

    h = eg_hash_slot_key(name_id, ns);
    mask = t->bucket_cap - 1u;
    pos = (size_t)(h & (uint64_t)mask);
    for (;;) {
        uint32_t existing = t->buckets[pos];
        if (existing == EG_SLOT_NONE) {
            break;
        }
        if (t->slots[existing].name_id == name_id && t->slots[existing].ns == ns) {
            return &t->slots[existing];
        }
        pos = (pos + 1u) & mask;
    }

    if (t->count >= (size_t)UINT32_MAX - 1u) {
        return NULL;
    }
    if (t->count == t->cap) {
        size_t next_cap = t->cap == 0u ? 8u : t->cap * 2u;
        EgDirectSlot *nslots;
        if (next_cap < t->cap || next_cap > SIZE_MAX / sizeof(EgDirectSlot)) {
            return NULL;
        }
        nslots = (EgDirectSlot *)realloc(t->slots, next_cap * sizeof(EgDirectSlot));
        if (nslots == NULL) {
            return NULL;
        }
        t->slots = nslots;
        t->cap = next_cap;
    }

    idx = (uint32_t)t->count;
    t->slots[idx].name_id = name_id;
    t->slots[idx].ns = ns;
    eg_layer_init(&t->slots[idx].direct);
    t->count += 1u;
    t->buckets[pos] = idx;
    return &t->slots[idx];
}

static void eg_import_table_init(EgImportTable *t) {
    memset(t, 0, sizeof(*t));
}

static void eg_import_table_clear(EgImportTable *t) {
    size_t i;
    for (i = 0u; i < t->count; ++i) {
        eg_layer_free(&t->slots[i].explicit_use);
        eg_layer_free(&t->slots[i].glob_use);
    }
    t->count = 0u;
    t->unnamed_count = 0u;
    for (i = 0u; i < t->bucket_cap; ++i) {
        t->buckets[i] = EG_SLOT_NONE;
    }
}

static void eg_import_table_free(EgImportTable *t) {
    size_t i;
    for (i = 0u; i < t->count; ++i) {
        eg_layer_free(&t->slots[i].explicit_use);
        eg_layer_free(&t->slots[i].glob_use);
    }
    free(t->slots);
    free(t->buckets);
    free(t->unnamed_traits);
    memset(t, 0, sizeof(*t));
}

static bool eg_import_table_rehash(EgImportTable *t, size_t new_cap) {
    uint32_t *nb;
    size_t i;
    size_t mask;
    if (new_cap > SIZE_MAX / sizeof(uint32_t)) {
        return false;
    }
    nb = (uint32_t *)malloc(new_cap * sizeof(uint32_t));
    if (nb == NULL) {
        return false;
    }
    for (i = 0u; i < new_cap; ++i) {
        nb[i] = EG_SLOT_NONE;
    }
    mask = new_cap - 1u;
    for (i = 0u; i < t->count; ++i) {
        uint64_t h = eg_hash_slot_key(t->slots[i].name_id, t->slots[i].ns);
        size_t pos = (size_t)(h & (uint64_t)mask);
        while (nb[pos] != EG_SLOT_NONE) {
            pos = (pos + 1u) & mask;
        }
        nb[pos] = (uint32_t)i;
    }
    free(t->buckets);
    t->buckets = nb;
    t->bucket_cap = new_cap;
    return true;
}

static const EgImportSlot *eg_import_table_find(
    const EgImportTable *t,
    EgStrId name_id,
    uint8_t ns
) {
    uint64_t h;
    size_t mask;
    size_t pos;
    if (t->bucket_cap == 0u || t->count == 0u) {
        return NULL;
    }
    h = eg_hash_slot_key(name_id, ns);
    mask = t->bucket_cap - 1u;
    pos = (size_t)(h & (uint64_t)mask);
    for (;;) {
        uint32_t idx = t->buckets[pos];
        if (idx == EG_SLOT_NONE) {
            return NULL;
        }
        if (t->slots[idx].name_id == name_id && t->slots[idx].ns == ns) {
            return &t->slots[idx];
        }
        pos = (pos + 1u) & mask;
    }
}

static EgImportSlot *eg_import_table_get_or_add(
    EgImportTable *t,
    EgStrId name_id,
    uint8_t ns
) {
    uint64_t h;
    size_t mask;
    size_t pos;
    uint32_t idx;

    if (t->count + 1u >= t->bucket_cap / 2u) {
        size_t next_bcap = t->bucket_cap == 0u ? 16u : t->bucket_cap * 2u;
        if (!eg_import_table_rehash(t, next_bcap)) {
            return NULL;
        }
    }

    h = eg_hash_slot_key(name_id, ns);
    mask = t->bucket_cap - 1u;
    pos = (size_t)(h & (uint64_t)mask);
    for (;;) {
        uint32_t existing = t->buckets[pos];
        if (existing == EG_SLOT_NONE) {
            break;
        }
        if (t->slots[existing].name_id == name_id && t->slots[existing].ns == ns) {
            return &t->slots[existing];
        }
        pos = (pos + 1u) & mask;
    }

    if (t->count >= (size_t)UINT32_MAX - 1u) {
        return NULL;
    }
    if (t->count == t->cap) {
        size_t next_cap = t->cap == 0u ? 8u : t->cap * 2u;
        EgImportSlot *nslots;
        if (next_cap < t->cap || next_cap > SIZE_MAX / sizeof(EgImportSlot)) {
            return NULL;
        }
        nslots = (EgImportSlot *)realloc(t->slots, next_cap * sizeof(EgImportSlot));
        if (nslots == NULL) {
            return NULL;
        }
        t->slots = nslots;
        t->cap = next_cap;
    }

    idx = (uint32_t)t->count;
    t->slots[idx].name_id = name_id;
    t->slots[idx].ns = ns;
    eg_layer_init(&t->slots[idx].explicit_use);
    eg_layer_init(&t->slots[idx].glob_use);
    t->count += 1u;
    t->buckets[pos] = idx;
    return &t->slots[idx];
}

static bool eg_import_table_add_unnamed_trait(
    const MbExportGraphImpl *g,
    EgImportTable *t,
    uint32_t item_idx
) {
    MbDefId def_id = g->items[item_idx].def_id;
    size_t i;
    size_t ins_pos = t->unnamed_count;

    for (i = 0u; i < t->unnamed_count; ++i) {
        MbDefId existing_def = g->items[t->unnamed_traits[i]].def_id;
        if (existing_def == def_id) {
            return true;
        }
        if (existing_def > def_id) {
            ins_pos = i;
            break;
        }
    }

    if (t->unnamed_count == t->unnamed_cap) {
        size_t next_cap = t->unnamed_cap == 0u ? 4u : t->unnamed_cap * 2u;
        uint32_t *nb;
        if (next_cap < t->unnamed_cap || next_cap > SIZE_MAX / sizeof(uint32_t)) {
            return false;
        }
        nb = (uint32_t *)realloc(t->unnamed_traits, next_cap * sizeof(uint32_t));
        if (nb == NULL) {
            return false;
        }
        t->unnamed_traits = nb;
        t->unnamed_cap = next_cap;
    }

    if (ins_pos < t->unnamed_count) {
        memmove(
            t->unnamed_traits + ins_pos + 1u,
            t->unnamed_traits + ins_pos,
            (t->unnamed_count - ins_pos) * sizeof(uint32_t)
        );
    }
    t->unnamed_traits[ins_pos] = item_idx;
    t->unnamed_count += 1u;
    return true;
}

static bool eg_import_table_merge_from(
    const MbExportGraphImpl *g,
    EgImportTable *dst,
    const EgImportTable *src
) {
    size_t i;
    for (i = 0u; i < src->count; ++i) {
        const EgImportSlot *ss = &src->slots[i];
        EgImportSlot *ds = eg_import_table_get_or_add(dst, ss->name_id, ss->ns);
        const EgCand *cands;
        size_t k;
        if (ds == NULL) {
            return false;
        }
        cands = eg_layer_data_const(&ss->explicit_use);
        for (k = 0u; k < ss->explicit_use.count; ++k) {
            if (!eg_layer_insert(g, &ds->explicit_use, cands[k].def_id, cands[k].item_idx, cands[k].vis)) {
                return false;
            }
        }
        cands = eg_layer_data_const(&ss->glob_use);
        for (k = 0u; k < ss->glob_use.count; ++k) {
            if (!eg_layer_insert(g, &ds->glob_use, cands[k].def_id, cands[k].item_idx, cands[k].vis)) {
                return false;
            }
        }
    }
    for (i = 0u; i < src->unnamed_count; ++i) {
        if (!eg_import_table_add_unnamed_trait(g, dst, src->unnamed_traits[i])) {
            return false;
        }
    }
    return true;
}

static bool eg_import_table_eq(const EgImportTable *a, const EgImportTable *b) {
    size_t i;
    if (a->count != b->count || a->unnamed_count != b->unnamed_count) {
        return false;
    }
    for (i = 0u; i < a->unnamed_count; ++i) {
        if (a->unnamed_traits[i] != b->unnamed_traits[i]) {
            return false;
        }
    }
    for (i = 0u; i < a->count; ++i) {
        const EgImportSlot *sa = &a->slots[i];
        const EgImportSlot *sb = eg_import_table_find(b, sa->name_id, sa->ns);
        if (sb == NULL) {
            return false;
        }
        if (!eg_layer_eq(&sa->explicit_use, &sb->explicit_use) ||
            !eg_layer_eq(&sa->glob_use, &sb->glob_use)) {
            return false;
        }
    }
    return true;
}

/* =========================================================================
 * Slot Lookup with Exact Layer Precedence & Visibility Filtering
 * ========================================================================= */

typedef struct EgCandVec {
    EgCand inline_buf[4];
    EgCand *heap_buf;
    size_t count;
    size_t cap;
    bool oom; /* Only a partial set is available on allocation failure. */
} EgCandVec;

static void eg_cand_vec_init(EgCandVec *v) {
    v->heap_buf = NULL;
    v->oom = false;
    v->count = 0u;
    v->cap = 4u;
}

static void eg_cand_vec_free(EgCandVec *v) {
    free(v->heap_buf);
    v->heap_buf = NULL;
    v->count = 0u;
    v->cap = 4u;
}

static const EgCand *eg_cand_vec_data(const EgCandVec *v) {
    return v->heap_buf != NULL ? v->heap_buf : v->inline_buf;
}

static bool eg_cand_vec_push_unique(const MbExportGraphImpl *g, EgCandVec *v, EgCand c) {
    EgCand *arr = v->heap_buf != NULL ? v->heap_buf : v->inline_buf;
    size_t i;
    for (i = 0u; i < v->count; ++i) {
        if (arr[i].def_id == c.def_id) {
            arr[i].vis = eg_vis_max(g, arr[i].vis, c.vis);
            return true;
        }
    }
    if (v->count == v->cap) {
        size_t next_cap = v->cap * 2u;
        EgCand *nb;
        if (next_cap < v->cap || next_cap > SIZE_MAX / sizeof(EgCand)) {
            return false;
        }
        if (v->heap_buf == NULL) {
            nb = (EgCand *)malloc(next_cap * sizeof(EgCand));
            if (nb == NULL) {
                return false;
            }
            memcpy(nb, v->inline_buf, v->count * sizeof(EgCand));
        } else {
            nb = (EgCand *)realloc(v->heap_buf, next_cap * sizeof(EgCand));
            if (nb == NULL) {
                return false;
            }
        }
        v->heap_buf = nb;
        v->cap = next_cap;
        arr = v->heap_buf;
    }
    arr[v->count] = c;
    v->count += 1u;
    return true;
}

static void eg_collect_visible_layer(
    const MbExportGraphImpl *g,
    const EgLayer *layer,
    MbModId viewer_mod,
    EgCandVec *out_vis,
    bool *out_saw_invisible
) {
    const EgCand *arr;
    size_t i;
    if (layer == NULL || layer->count == 0u) {
        return;
    }
    arr = eg_layer_data_const(layer);
    for (i = 0u; i < layer->count; ++i) {
        if (eg_vis_allows(g, arr[i].vis, viewer_mod)) {
            if (!eg_cand_vec_push_unique(g, out_vis, arr[i])) {
                out_vis->oom = true;
                return;
            }
        } else {
            *out_saw_invisible = true;
        }
    }
}

/*
 * Resolve `(target_mod, name_id, ns)` as seen from `viewer_mod`.
 *
 * Precedence:
 *   1. Direct definitions in `target_mod` shadow glob imports; if a distinct
 *      visible explicit import also exists in `target_mod`, both are returned
 *      so duplicate-definition ambiguity is surfaced.
 *   2. Explicit `use` imports in `target_mod` shadow glob imports.
 *   3. Glob `use ...::*` imports in `target_mod`.
 *
 * Returns:
 *   - MB_EG_RES_OK (out_vis->count == 1)
 *   An allocation failure leaves at least four distinct candidates, so
 *   ambiguity remains certain. Callers needing the full set must check oom.
 *   - MB_EG_RES_AMBIGUOUS (out_vis->count >= 2)
 *   - MB_EG_RES_PRIVATE (binding exists but none visible to viewer_mod)
 *   - MB_EG_RES_NOT_FOUND
 */
static MbEgResStatus eg_lookup_slot(
    const MbExportGraphImpl *g,
    const EgImportTable *imports,
    MbModId target_mod,
    EgStrId name_id,
    uint8_t ns,
    MbModId viewer_mod,
    EgCandVec *out_vis
) {
    const EgDirectSlot *dslot = eg_direct_table_find(&g->direct_tables[target_mod], name_id, ns);
    const EgImportSlot *islot = (imports != NULL)
        ? eg_import_table_find(&imports[target_mod], name_id, ns)
        : NULL;
    bool saw_invisible = false;

    out_vis->count = 0u;

    /* Layer 1: Direct definitions */
    if (dslot != NULL && dslot->direct.count > 0u) {
        eg_collect_visible_layer(g, &dslot->direct, viewer_mod, out_vis, &saw_invisible);
        if (out_vis->count == 0u) {
            return MB_EG_RES_PRIVATE;
        }
        /* Check if a distinct explicit import collides with the direct def */
        if (islot != NULL && islot->explicit_use.count > 0u) {
            bool dummy_inv = false;
            eg_collect_visible_layer(g, &islot->explicit_use, viewer_mod, out_vis, &dummy_inv);
        }
        return (out_vis->count == 1u) ? MB_EG_RES_OK : MB_EG_RES_AMBIGUOUS;
    }

    /* Layer 2: Explicit `use` imports (shadow globs) */
    if (islot != NULL && islot->explicit_use.count > 0u) {
        eg_collect_visible_layer(g, &islot->explicit_use, viewer_mod, out_vis, &saw_invisible);
        if (out_vis->count > 0u) {
            return (out_vis->count == 1u) ? MB_EG_RES_OK : MB_EG_RES_AMBIGUOUS;
        }
    }

    /* Layer 3: Glob `use ...::*` imports */
    if (islot != NULL && islot->glob_use.count > 0u) {
        eg_collect_visible_layer(g, &islot->glob_use, viewer_mod, out_vis, &saw_invisible);
        if (out_vis->count > 0u) {
            return (out_vis->count == 1u) ? MB_EG_RES_OK : MB_EG_RES_AMBIGUOUS;
        }
    }

    return saw_invisible ? MB_EG_RES_PRIVATE : MB_EG_RES_NOT_FOUND;
}

/* =========================================================================
 * Extern Crate Lookup & Module Prefix Resolution
 * ========================================================================= */

static MbCrateId eg_find_extern_crate(
    const MbExportGraphImpl *g,
    MbCrateId from_crate,
    EgStrId name_id
) {
    const EgCrate *c;
    size_t i;
    if (from_crate == MB_CRATE_NONE || (size_t)from_crate >= g->crate_count) {
        return MB_CRATE_NONE;
    }
    c = &g->crates[from_crate];
    for (i = 0u; i < c->extern_count; ++i) {
        if (c->externs[i].alias_id == name_id) {
            return c->externs[i].target_crate;
        }
    }
    if (c->name_id == name_id) {
        return from_crate;
    }
    return MB_CRATE_NONE;
}

typedef struct EgModTarget {
    MbEgResStatus status;
    MbModId mod_id;
    uint32_t item_idx;
    EgVisScope vis;
    MbDefId ambig_def_id;
    size_t failed_seg_idx;
} EgModTarget;

static EgModTarget eg_resolve_mod_prefix(
    const MbExportGraphImpl *g,
    const EgImportTable *imports,
    MbModId from_mod,
    bool leading_colon,
    const EgStrId *segs,
    size_t seg_count
) {
    EgModTarget res;
    MbCrateId from_crate;
    MbModId cur_mod;
    uint32_t cur_item_idx;
    EgVisScope cur_vis;
    size_t idx = 0u;
    EgVisScope pub_vis;

    memset(&res, 0, sizeof(res));
    res.status = MB_EG_RES_INVALID_PATH;
    res.mod_id = MB_MOD_NONE;
    res.item_idx = EG_ITEM_NONE;
    res.ambig_def_id = MB_DEF_NONE;

    pub_vis.kind = MB_VIS_PUB;
    pub_vis.scope_mod = MB_MOD_NONE;

    if (from_mod == MB_MOD_NONE || (size_t)from_mod >= g->mod_count || seg_count == 0u) {
        return res;
    }
    from_crate = g->mods[from_mod].crate_id;

    if (leading_colon) {
        MbCrateId ext;
        if (segs[0] == EG_STR_NONE || segs[0] == g->kw_crate ||
            segs[0] == g->kw_self || segs[0] == g->kw_super) {
            res.status = MB_EG_RES_INVALID_PATH;
            res.failed_seg_idx = 0u;
            return res;
        }
        ext = eg_find_extern_crate(g, from_crate, segs[0]);
        if (ext == MB_CRATE_NONE) {
            res.status = MB_EG_RES_NOT_FOUND;
            res.failed_seg_idx = 0u;
            return res;
        }
        cur_mod = g->crates[ext].root_mod;
        cur_item_idx = g->mods[cur_mod].self_item_idx;
        cur_vis = pub_vis;
        idx = 1u;
    } else if (segs[0] == g->kw_crate) {
        cur_mod = g->crates[from_crate].root_mod;
        cur_item_idx = g->mods[cur_mod].self_item_idx;
        cur_vis = pub_vis;
        idx = 1u;
    } else if (segs[0] == g->kw_self) {
        cur_mod = from_mod;
        idx = 1u;
        while (idx < seg_count && segs[idx] == g->kw_super) {
            if (g->mods[cur_mod].parent_mod == MB_MOD_NONE) {
                res.status = MB_EG_RES_INVALID_PATH;
                res.failed_seg_idx = idx;
                return res;
            }
            cur_mod = g->mods[cur_mod].parent_mod;
            idx += 1u;
        }
        cur_item_idx = g->mods[cur_mod].self_item_idx;
        cur_vis = g->mods[cur_mod].own_vis;
    } else if (segs[0] == g->kw_super) {
        cur_mod = from_mod;
        while (idx < seg_count && segs[idx] == g->kw_super) {
            if (g->mods[cur_mod].parent_mod == MB_MOD_NONE) {
                res.status = MB_EG_RES_INVALID_PATH;
                res.failed_seg_idx = idx;
                return res;
            }
            cur_mod = g->mods[cur_mod].parent_mod;
            idx += 1u;
        }
        cur_item_idx = g->mods[cur_mod].self_item_idx;
        cur_vis = g->mods[cur_mod].own_vis;
    } else {
        EgCandVec cands;
        MbEgResStatus st;
        if (segs[0] == EG_STR_NONE) {
            res.status = MB_EG_RES_NOT_FOUND;
            res.failed_seg_idx = 0u;
            return res;
        }
        eg_cand_vec_init(&cands);
        st = eg_lookup_slot(g, imports, from_mod, segs[0], (uint8_t)MB_NS_TYPE, from_mod, &cands);
        if (st == MB_EG_RES_OK) {
            const EgCand *c = &eg_cand_vec_data(&cands)[0];
            MbModId tmod = g->items[c->item_idx].target_mod;
            if (tmod == MB_MOD_NONE) {
                eg_cand_vec_free(&cands);
                res.status = MB_EG_RES_INVALID_PATH;
                res.failed_seg_idx = 0u;
                return res;
            }
            cur_mod = tmod;
            cur_item_idx = c->item_idx;
            cur_vis = c->vis;
            idx = 1u;
            eg_cand_vec_free(&cands);
        } else if (st == MB_EG_RES_AMBIGUOUS) {
            const EgCand *arr = eg_cand_vec_data(&cands);
            res.status = MB_EG_RES_AMBIGUOUS;
            res.ambig_def_id = arr[1].def_id;
            res.failed_seg_idx = 0u;
            eg_cand_vec_free(&cands);
            return res;
        } else if (st == MB_EG_RES_PRIVATE) {
            eg_cand_vec_free(&cands);
            res.status = MB_EG_RES_PRIVATE;
            res.failed_seg_idx = 0u;
            return res;
        } else {
            MbCrateId ext;
            eg_cand_vec_free(&cands);
            ext = eg_find_extern_crate(g, from_crate, segs[0]);
            if (ext == MB_CRATE_NONE) {
                res.status = MB_EG_RES_NOT_FOUND;
                res.failed_seg_idx = 0u;
                return res;
            }
            cur_mod = g->crates[ext].root_mod;
            cur_item_idx = g->mods[cur_mod].self_item_idx;
            cur_vis = pub_vis;
            idx = 1u;
        }
    }

    while (idx < seg_count) {
        EgCandVec cands;
        MbEgResStatus st;
        EgStrId sid = segs[idx];

        if (sid == EG_STR_NONE) {
            res.status = MB_EG_RES_NOT_FOUND;
            res.failed_seg_idx = idx;
            return res;
        }
        if (sid == g->kw_crate || sid == g->kw_self || sid == g->kw_super) {
            res.status = MB_EG_RES_INVALID_PATH;
            res.failed_seg_idx = idx;
            return res;
        }

        eg_cand_vec_init(&cands);
        st = eg_lookup_slot(g, imports, cur_mod, sid, (uint8_t)MB_NS_TYPE, from_mod, &cands);
        if (st == MB_EG_RES_OK) {
            const EgCand *c = &eg_cand_vec_data(&cands)[0];
            MbModId tmod = g->items[c->item_idx].target_mod;
            if (tmod == MB_MOD_NONE) {
                eg_cand_vec_free(&cands);
                res.status = MB_EG_RES_INVALID_PATH;
                res.failed_seg_idx = idx;
                return res;
            }
            cur_mod = tmod;
            cur_item_idx = c->item_idx;
            cur_vis = c->vis;
            eg_cand_vec_free(&cands);
        } else if (st == MB_EG_RES_AMBIGUOUS) {
            const EgCand *arr = eg_cand_vec_data(&cands);
            res.status = MB_EG_RES_AMBIGUOUS;
            res.ambig_def_id = arr[1].def_id;
            res.failed_seg_idx = idx;
            eg_cand_vec_free(&cands);
            return res;
        } else {
            eg_cand_vec_free(&cands);
            res.status = st;
            res.failed_seg_idx = idx;
            return res;
        }

        idx += 1u;
    }

    res.status = MB_EG_RES_OK;
    res.mod_id = cur_mod;
    res.item_idx = cur_item_idx;
    res.vis = cur_vis;
    return res;
}

/* =========================================================================
 * Internal Creation Helpers
 * ========================================================================= */

static MbModId eg_alloc_mod(
    MbExportGraphImpl *g,
    MbCrateId crate_id,
    MbModId parent_mod,
    EgStrId name_id,
    bool is_enum_scope,
    EgVisScope own_vis
) {
    MbModId id;
    if (g->mod_count >= (size_t)UINT32_MAX - 1u) {
        return MB_MOD_NONE;
    }
    if (g->mod_count == g->mod_cap) {
        size_t next_cap = g->mod_cap == 0u ? 16u : g->mod_cap * 2u;
        EgMod *nm;
        EgDirectTable *ndt;
        EgImportTable *nit;
        if (next_cap < g->mod_cap ||
            next_cap > SIZE_MAX / sizeof(EgMod) ||
            next_cap > SIZE_MAX / sizeof(EgDirectTable) ||
            next_cap > SIZE_MAX / sizeof(EgImportTable)) {
            return MB_MOD_NONE;
        }
        nm = (EgMod *)realloc(g->mods, next_cap * sizeof(EgMod));
        if (nm == NULL) {
            return MB_MOD_NONE;
        }
        g->mods = nm;
        ndt = (EgDirectTable *)realloc(g->direct_tables, next_cap * sizeof(EgDirectTable));
        if (ndt == NULL) {
            return MB_MOD_NONE;
        }
        g->direct_tables = ndt;
        nit = (EgImportTable *)realloc(g->import_tables, next_cap * sizeof(EgImportTable));
        if (nit == NULL) {
            return MB_MOD_NONE;
        }
        g->import_tables = nit;
        g->mod_cap = next_cap;
    }

    id = (MbModId)g->mod_count;
    g->mods[id].id = id;
    g->mods[id].crate_id = crate_id;
    g->mods[id].parent_mod = parent_mod;
    g->mods[id].depth = (parent_mod == MB_MOD_NONE) ? 0u : (g->mods[parent_mod].depth + 1u);
    g->mods[id].name_id = name_id;
    g->mods[id].self_item_idx = EG_ITEM_NONE;
    g->mods[id].is_enum_scope = is_enum_scope;
    g->mods[id].own_vis = own_vis;
    eg_direct_table_init(&g->direct_tables[id]);
    eg_import_table_init(&g->import_tables[id]);
    g->mod_count += 1u;
    return id;
}

static uint32_t eg_alloc_item(
    MbExportGraphImpl *g,
    MbModId owner_mod,
    MbDefId def_id,
    EgStrId name_id,
    EgStrId c_symbol_id,
    MbSymKind kind,
    uint8_t ns_mask,
    MbVis vis,
    MbModId target_mod
) {
    uint32_t idx;
    if (g->item_count >= (size_t)UINT32_MAX - 1u) {
        return EG_ITEM_NONE;
    }
    if (g->item_count == g->item_cap) {
        size_t next_cap = g->item_cap == 0u ? 32u : g->item_cap * 2u;
        EgItem *ni;
        if (next_cap < g->item_cap || next_cap > SIZE_MAX / sizeof(EgItem)) {
            return EG_ITEM_NONE;
        }
        ni = (EgItem *)realloc(g->items, next_cap * sizeof(EgItem));
        if (ni == NULL) {
            return EG_ITEM_NONE;
        }
        g->items = ni;
        g->item_cap = next_cap;
    }

    idx = (uint32_t)g->item_count;
    g->items[idx].def_id = def_id;
    g->items[idx].crate_id = g->mods[owner_mod].crate_id;
    g->items[idx].owner_mod = owner_mod;
    g->items[idx].target_mod = target_mod;
    g->items[idx].kind = kind;
    g->items[idx].ns_mask = ns_mask;
    g->items[idx].vis = vis;
    g->items[idx].name_id = name_id;
    g->items[idx].c_symbol_id = c_symbol_id;
    g->item_count += 1u;
    return idx;
}

static bool eg_bind_direct_item(
    MbExportGraphImpl *g,
    MbModId owner_mod,
    uint32_t item_idx,
    EgStrId name_id,
    uint8_t ns_mask,
    EgVisScope vs
) {
    uint8_t ns;
    MbDefId def_id = g->items[item_idx].def_id;
    EgDirectTable *table = &g->direct_tables[owner_mod];
    size_t indices[MB_NS_COUNT];
    size_t count = 0u;
    /* Reserve every namespace before publishing any binding. A later
     * get_or_add can relocate slots, so retain indices across growth. */
    for (ns = 0u; ns < (uint8_t)MB_NS_COUNT; ++ns) {
        if ((ns_mask & (uint8_t)(1u << ns)) != 0u) {
            EgDirectSlot *slot = eg_direct_table_get_or_add(table, name_id, ns);
            if (slot == NULL || !eg_layer_reserve_one(&slot->direct)) {
                return false;
            }
            indices[count++] = (size_t)(slot - table->slots);
        }
    }
    for (size_t i = 0u; i < count; ++i) {
        if (!eg_layer_insert(g, &table->slots[indices[i]].direct, def_id, item_idx, vs)) {
            return false;
        }
    }
    return true;
}

static bool eg_push_use_raw(
    MbExportGraphImpl *g,
    MbModId in_mod,
    MbVis vis,
    EgUseKind kind,
    bool leading_colon,
    const EgStrId *segs,
    size_t seg_count,
    EgStrId alias_id
) {
    EgStrId *seg_copy;
    EgUse *u;

    if (in_mod == MB_MOD_NONE || (size_t)in_mod >= g->mod_count || seg_count == 0u) {
        return false;
    }
    if (seg_count > SIZE_MAX / sizeof(EgStrId)) {
        return false;
    }

    if (g->use_count == g->use_cap) {
        size_t next_cap = g->use_cap == 0u ? 32u : g->use_cap * 2u;
        EgUse *nu;
        if (next_cap < g->use_cap || next_cap > SIZE_MAX / sizeof(EgUse)) {
            return false;
        }
        nu = (EgUse *)realloc(g->uses, next_cap * sizeof(EgUse));
        if (nu == NULL) {
            return false;
        }
        g->uses = nu;
        g->use_cap = next_cap;
    }

    seg_copy = (EgStrId *)malloc(seg_count * sizeof(EgStrId));
    if (seg_copy == NULL) {
        return false;
    }
    memcpy(seg_copy, segs, seg_count * sizeof(EgStrId));

    u = &g->uses[g->use_count];
    u->in_mod = in_mod;
    u->vis = vis;
    u->kind = kind;
    u->leading_colon = leading_colon;
    u->segs = seg_copy;
    u->seg_count = seg_count;
    u->alias_id = alias_id;
    g->use_count += 1u;
    return true;
}

/* =========================================================================
 * Lifecycle
 * ========================================================================= */

bool mb_eg_init(MbExportGraph *g) {
    MbExportGraphImpl *impl;
    if (g == NULL) {
        return false;
    }
    g->impl = NULL;
    impl = (MbExportGraphImpl *)calloc(1u, sizeof(MbExportGraphImpl));
    if (impl == NULL) {
        return false;
    }
    if (!eg_intern_init(&impl->intern)) {
        free(impl);
        return false;
    }
    impl->kw_crate = eg_intern_cstr(&impl->intern, "crate");
    impl->kw_self = eg_intern_cstr(&impl->intern, "self");
    impl->kw_super = eg_intern_cstr(&impl->intern, "super");
    impl->kw_underscore = eg_intern_cstr(&impl->intern, "_");
    if (impl->kw_crate == EG_STR_NONE || impl->kw_self == EG_STR_NONE ||
        impl->kw_super == EG_STR_NONE || impl->kw_underscore == EG_STR_NONE) {
        eg_intern_free(&impl->intern);
        free(impl);
        return false;
    }
    impl->next_synth_def = EG_SYNTH_DEF_BASE;
    g->impl = impl;
    return true;
}

static void eg_truncate_uses(MbExportGraphImpl *impl, size_t count) {
    while (impl->use_count > count) {
        free(impl->uses[--impl->use_count].segs);
    }
}

void mb_eg_free(MbExportGraph *g) {
    MbExportGraphImpl *impl;
    size_t i;
    if (g == NULL || g->impl == NULL) {
        return;
    }
    impl = g->impl;
    for (i = 0u; i < impl->crate_count; ++i) {
        free(impl->crates[i].externs);
    }
    free(impl->crates);

    for (i = 0u; i < impl->mod_count; ++i) {
        eg_direct_table_free(&impl->direct_tables[i]);
        eg_import_table_free(&impl->import_tables[i]);
    }
    free(impl->mods);
    free(impl->direct_tables);
    free(impl->import_tables);

    free(impl->items);

    eg_truncate_uses(impl, 0u);
    free(impl->uses);

    eg_intern_free(&impl->intern);
    free(impl);
    g->impl = NULL;
}

/* =========================================================================
 * Crate, Module & Item Registration
 * ========================================================================= */

uint8_t mb_eg_default_ns_mask(MbSymKind kind) {
    switch (kind) {
        case MB_SYM_STRUCT:
        case MB_SYM_ENUM:
        case MB_SYM_UNION:
        case MB_SYM_TYPE_ALIAS:
        case MB_SYM_TRAIT:
        case MB_SYM_MOD:
            return MB_NS_MASK_TYPE;
        case MB_SYM_FN:
        case MB_SYM_CONST:
        case MB_SYM_STATIC:
        case MB_SYM_VARIANT:
            return MB_NS_MASK_VALUE;
        case MB_SYM_MACRO:
            return MB_NS_MASK_MACRO;
        case MB_SYM_REEXPORT:
            return 0u; /* A re-export needs its target's namespace mask. */
    }
    return MB_NS_MASK_TYPE;
}

MbCrateId mb_eg_add_crate(MbExportGraph *g, const char *crate_name, MbDefId root_mod_def_id) {
    MbExportGraphImpl *impl;
    EgStrId name_id;
    MbCrateId cid;
    MbModId root_mod;
    EgVisScope pub_vis;
    MbDefId def_id;
    uint32_t item_idx;

    if (g == NULL || g->impl == NULL || crate_name == NULL || crate_name[0] == '\0') {
        return MB_CRATE_NONE;
    }
    impl = g->impl;

    name_id = eg_intern_cstr(&impl->intern, crate_name);
    if (name_id == EG_STR_NONE) {
        return MB_CRATE_NONE;
    }

    if (impl->crate_count >= (size_t)UINT32_MAX - 1u) {
        return MB_CRATE_NONE;
    }
    if (impl->crate_count == impl->crate_cap) {
        size_t next_cap = impl->crate_cap == 0u ? 8u : impl->crate_cap * 2u;
        EgCrate *nc;
        if (next_cap < impl->crate_cap || next_cap > SIZE_MAX / sizeof(EgCrate)) {
            return MB_CRATE_NONE;
        }
        nc = (EgCrate *)realloc(impl->crates, next_cap * sizeof(EgCrate));
        if (nc == NULL) {
            return MB_CRATE_NONE;
        }
        impl->crates = nc;
        impl->crate_cap = next_cap;
    }

    cid = (MbCrateId)impl->crate_count;
    pub_vis.kind = MB_VIS_PUB;
    pub_vis.scope_mod = MB_MOD_NONE;

    root_mod = eg_alloc_mod(impl, cid, MB_MOD_NONE, name_id, false, pub_vis);
    if (root_mod == MB_MOD_NONE) {
        return MB_CRATE_NONE;
    }

    def_id = (root_mod_def_id != MB_DEF_NONE) ? root_mod_def_id : impl->next_synth_def++;
    item_idx = eg_alloc_item(
        impl, root_mod, def_id, name_id, EG_STR_NONE,
        MB_SYM_MOD, MB_NS_MASK_TYPE, MB_VIS_PUB, root_mod
    );
    if (item_idx == EG_ITEM_NONE) {
        impl->mod_count -= 1u;
        return MB_CRATE_NONE;
    }
    impl->mods[root_mod].self_item_idx = item_idx;

    impl->crates[cid].id = cid;
    impl->crates[cid].name_id = name_id;
    impl->crates[cid].root_mod = root_mod;
    impl->crates[cid].externs = NULL;
    impl->crates[cid].extern_count = 0u;
    impl->crates[cid].extern_cap = 0u;
    impl->crate_count += 1u;
    return cid;
}

MbModId mb_eg_crate_root_mod(const MbExportGraph *g, MbCrateId crate_id) {
    if (g == NULL || g->impl == NULL || crate_id == MB_CRATE_NONE ||
        (size_t)crate_id >= g->impl->crate_count) {
        return MB_MOD_NONE;
    }
    return g->impl->crates[crate_id].root_mod;
}

bool mb_eg_add_extern_crate(
    MbExportGraph *g,
    MbCrateId from_crate,
    const char *extern_name,
    MbCrateId target_crate
) {
    MbExportGraphImpl *impl;
    EgCrate *c;
    EgStrId alias_id;
    size_t i;

    if (g == NULL || g->impl == NULL || extern_name == NULL || extern_name[0] == '\0') {
        return false;
    }
    impl = g->impl;
    if (from_crate == MB_CRATE_NONE || (size_t)from_crate >= impl->crate_count ||
        target_crate == MB_CRATE_NONE || (size_t)target_crate >= impl->crate_count) {
        return false;
    }

    alias_id = eg_intern_cstr(&impl->intern, extern_name);
    if (alias_id == EG_STR_NONE) {
        return false;
    }

    c = &impl->crates[from_crate];
    for (i = 0u; i < c->extern_count; ++i) {
        if (c->externs[i].alias_id == alias_id) {
            c->externs[i].target_crate = target_crate;
            return true;
        }
    }

    if (c->extern_count == c->extern_cap) {
        size_t next_cap = c->extern_cap == 0u ? 8u : c->extern_cap * 2u;
        EgExternBinding *nb;
        if (next_cap < c->extern_cap || next_cap > SIZE_MAX / sizeof(EgExternBinding)) {
            return false;
        }
        nb = (EgExternBinding *)realloc(c->externs, next_cap * sizeof(EgExternBinding));
        if (nb == NULL) {
            return false;
        }
        c->externs = nb;
        c->extern_cap = next_cap;
    }

    c->externs[c->extern_count].alias_id = alias_id;
    c->externs[c->extern_count].target_crate = target_crate;
    c->extern_count += 1u;
    return true;
}

MbModId mb_eg_add_mod(
    MbExportGraph *g,
    MbModId parent_mod,
    const char *mod_name,
    MbVis vis,
    MbDefId mod_def_id,
    const char *c_symbol
) {
    MbExportGraphImpl *impl;
    EgStrId name_id;
    EgStrId csym_id = EG_STR_NONE;
    EgVisScope vs;
    MbModId child_mod;
    MbDefId def_id;
    uint32_t item_idx;

    if (g == NULL || g->impl == NULL || mod_name == NULL || mod_name[0] == '\0') {
        return MB_MOD_NONE;
    }
    impl = g->impl;
    if (parent_mod == MB_MOD_NONE || (size_t)parent_mod >= impl->mod_count) {
        return MB_MOD_NONE;
    }

    name_id = eg_intern_cstr(&impl->intern, mod_name);
    if (name_id == EG_STR_NONE) {
        return MB_MOD_NONE;
    }
    if (c_symbol != NULL && c_symbol[0] != '\0') {
        csym_id = eg_intern_cstr(&impl->intern, c_symbol);
        if (csym_id == EG_STR_NONE) {
            return MB_MOD_NONE;
        }
    }

    vs = eg_make_vis_scope(impl, parent_mod, vis);
    child_mod = eg_alloc_mod(impl, impl->mods[parent_mod].crate_id, parent_mod, name_id, false, vs);
    if (child_mod == MB_MOD_NONE) {
        return MB_MOD_NONE;
    }

    def_id = (mod_def_id != MB_DEF_NONE) ? mod_def_id : impl->next_synth_def++;
    item_idx = eg_alloc_item(
        impl, parent_mod, def_id, name_id, csym_id,
        MB_SYM_MOD, MB_NS_MASK_TYPE, vis, child_mod
    );
    if (item_idx == EG_ITEM_NONE) {
        impl->mod_count -= 1u;
        return MB_MOD_NONE;
    }
    impl->mods[child_mod].self_item_idx = item_idx;

    if (!eg_bind_direct_item(impl, parent_mod, item_idx, name_id, MB_NS_MASK_TYPE, vs)) {
        impl->item_count -= 1u;
        impl->mod_count -= 1u;
        return MB_MOD_NONE;
    }
    return child_mod;
}

bool mb_eg_add_item(
    MbExportGraph *g,
    MbModId owner_mod,
    MbDefId def_id,
    const char *name,
    const char *c_symbol,
    MbSymKind kind,
    uint8_t ns_mask,
    MbVis vis
) {
    MbExportGraphImpl *impl;
    EgStrId name_id;
    EgStrId csym_id = EG_STR_NONE;
    uint8_t eff_mask;
    EgVisScope vs;
    uint32_t item_idx;

    if (g == NULL || g->impl == NULL || name == NULL || name[0] == '\0' || def_id == MB_DEF_NONE) {
        return false;
    }
    impl = g->impl;
    if (owner_mod == MB_MOD_NONE || (size_t)owner_mod >= impl->mod_count) {
        return false;
    }

    eff_mask = (ns_mask == 0u) ? mb_eg_default_ns_mask(kind) : (uint8_t)(ns_mask & MB_NS_MASK_ALL);
    if (eff_mask == 0u) {
        return false;
    }

    name_id = eg_intern_cstr(&impl->intern, name);
    if (name_id == EG_STR_NONE) {
        return false;
    }
    if (c_symbol != NULL && c_symbol[0] != '\0') {
        csym_id = eg_intern_cstr(&impl->intern, c_symbol);
        if (csym_id == EG_STR_NONE) {
            return false;
        }
    }

    vs = eg_make_vis_scope(impl, owner_mod, vis);
    item_idx = eg_alloc_item(
        impl, owner_mod, def_id, name_id, csym_id,
        kind, eff_mask, vis, MB_MOD_NONE
    );
    if (item_idx == EG_ITEM_NONE) {
        return false;
    }
    if (!eg_bind_direct_item(impl, owner_mod, item_idx, name_id, eff_mask, vs)) {
        impl->item_count -= 1u;
        return false;
    }
    return true;
}

bool mb_eg_add_tuple_struct(
    MbExportGraph *g,
    MbModId owner_mod,
    MbDefId def_id,
    const char *name,
    const char *c_symbol,
    MbVis vis
) {
    return mb_eg_add_item(
        g, owner_mod, def_id, name, c_symbol,
        MB_SYM_STRUCT, (uint8_t)(MB_NS_MASK_TYPE | MB_NS_MASK_VALUE), vis
    );
}

bool mb_eg_add_enum_variant(
    MbExportGraph *g,
    MbDefId enum_def_id,
    MbDefId variant_def_id,
    const char *variant_name,
    const char *c_symbol,
    uint8_t ns_mask
) {
    MbExportGraphImpl *impl;
    size_t i;
    uint32_t enum_idx = EG_ITEM_NONE;
    MbModId enum_owner;
    MbVis enum_vis;
    MbModId scope_mod;
    EgStrId name_id;
    EgStrId csym_id = EG_STR_NONE;
    uint8_t eff_mask;
    EgVisScope vs;
    uint32_t var_idx;

    if (g == NULL || g->impl == NULL || enum_def_id == MB_DEF_NONE ||
        variant_def_id == MB_DEF_NONE || variant_name == NULL || variant_name[0] == '\0') {
        return false;
    }
    impl = g->impl;

    for (i = 0u; i < impl->item_count; ++i) {
        if (impl->items[i].def_id == enum_def_id && impl->items[i].kind == MB_SYM_ENUM) {
            enum_idx = (uint32_t)i;
            break;
        }
    }
    if (enum_idx == EG_ITEM_NONE) {
        return false;
    }

    enum_owner = impl->items[enum_idx].owner_mod;
    enum_vis = impl->items[enum_idx].vis;
    vs = eg_make_vis_scope(impl, enum_owner, enum_vis);

    name_id = eg_intern_cstr(&impl->intern, variant_name);
    if (name_id == EG_STR_NONE) {
        return false;
    }
    if (c_symbol != NULL && c_symbol[0] != '\0') {
        csym_id = eg_intern_cstr(&impl->intern, c_symbol);
        if (csym_id == EG_STR_NONE) {
            return false;
        }
    }

    eff_mask = (ns_mask == 0u)
        ? (uint8_t)(MB_NS_MASK_TYPE | MB_NS_MASK_VALUE)
        : (uint8_t)(ns_mask & MB_NS_MASK_ALL);
    if (eff_mask == 0u) {
        return false;
    }

    scope_mod = impl->items[enum_idx].target_mod;
    if (scope_mod == MB_MOD_NONE) {
        scope_mod = eg_alloc_mod(
            impl, impl->mods[enum_owner].crate_id, enum_owner,
            impl->items[enum_idx].name_id, true, vs
        );
        if (scope_mod == MB_MOD_NONE) {
            return false;
        }
    }

    var_idx = eg_alloc_item(
        impl, scope_mod, variant_def_id, name_id, csym_id,
        MB_SYM_VARIANT, eff_mask, enum_vis, MB_MOD_NONE
    );
    /* Variant inherits the enum's visibility scope rooted at enum_owner. */
    if (var_idx == EG_ITEM_NONE ||
        !eg_bind_direct_item(impl, scope_mod, var_idx, name_id, eff_mask, vs)) {
        if (var_idx != EG_ITEM_NONE) {
            impl->item_count -= 1u;
        }
        if (impl->items[enum_idx].target_mod == MB_MOD_NONE) {
            eg_direct_table_free(&impl->direct_tables[scope_mod]);
            impl->mod_count -= 1u;
        }
        return false;
    }
    impl->items[enum_idx].target_mod = scope_mod;
    return true;
}

/* =========================================================================
 * `use` Statement & Tree Registration
 * ========================================================================= */

static bool eg_is_path_keyword(const MbExportGraphImpl *g, EgStrId id) {
    return id == g->kw_crate || id == g->kw_self || id == g->kw_super;
}

bool mb_eg_add_use_self(
    MbExportGraph *g,
    MbModId in_mod,
    MbVis vis,
    bool leading_colon,
    const char *const *segs,
    size_t seg_count,
    const char *alias_or_null
) {
    MbExportGraphImpl *impl;
    EgStrId *ids;
    EgStrId alias_id;
    size_t i;
    bool ok;

    if (g == NULL || g->impl == NULL || segs == NULL || seg_count == 0u) {
        return false;
    }
    impl = g->impl;
    if (in_mod == MB_MOD_NONE || (size_t)in_mod >= impl->mod_count) {
        return false;
    }
    if (seg_count > SIZE_MAX / sizeof(*segs) || seg_count > SIZE_MAX / sizeof(*ids)) {
        return false;
    }

    ids = (EgStrId *)malloc(seg_count * sizeof(EgStrId));
    if (ids == NULL) {
        return false;
    }
    for (i = 0u; i < seg_count; ++i) {
        if (segs[i] == NULL || segs[i][0] == '\0') {
            free(ids);
            return false;
        }
        ids[i] = eg_intern_cstr(&impl->intern, segs[i]);
        if (ids[i] == EG_STR_NONE) {
            free(ids);
            return false;
        }
    }

    if (alias_or_null != NULL && alias_or_null[0] != '\0') {
        alias_id = eg_intern_cstr(&impl->intern, alias_or_null);
        if (alias_id == EG_STR_NONE || eg_is_path_keyword(impl, alias_id)) {
            free(ids);
            return false;
        }
    } else {
        alias_id = ids[seg_count - 1u];
        if (eg_is_path_keyword(impl, alias_id)) {
            free(ids);
            return false;
        }
    }

    ok = eg_push_use_raw(impl, in_mod, vis, EG_USE_SELF, leading_colon, ids, seg_count, alias_id);
    free(ids);
    return ok;
}

bool mb_eg_add_use(
    MbExportGraph *g,
    MbModId in_mod,
    MbVis vis,
    bool leading_colon,
    const char *const *segs,
    size_t seg_count,
    const char *alias_or_null,
    bool is_glob
) {
    MbExportGraphImpl *impl;
    EgStrId *ids;
    EgStrId alias_id = EG_STR_NONE;
    size_t i;
    bool ok;

    if (g == NULL || g->impl == NULL || segs == NULL || seg_count == 0u) {
        return false;
    }
    impl = g->impl;
    if (in_mod == MB_MOD_NONE || (size_t)in_mod >= impl->mod_count) {
        return false;
    }
    if (is_glob && alias_or_null != NULL && alias_or_null[0] != '\0') {
        return false;
    }

    if (seg_count > SIZE_MAX / sizeof(*segs) || seg_count > SIZE_MAX / sizeof(*ids)) {
        return false;
    }
    /* Handle explicit trailing `"self"` segment (`use a::b::self [as alias];`) */
    if (!is_glob && seg_count >= 2u && segs[seg_count - 1u] != NULL &&
        strcmp(segs[seg_count - 1u], "self") == 0) {
        return mb_eg_add_use_self(
            g, in_mod, vis, leading_colon, segs, seg_count - 1u, alias_or_null
        );
    }

    ids = (EgStrId *)malloc(seg_count * sizeof(EgStrId));
    if (ids == NULL) {
        return false;
    }
    for (i = 0u; i < seg_count; ++i) {
        if (segs[i] == NULL || segs[i][0] == '\0') {
            free(ids);
            return false;
        }
        ids[i] = eg_intern_cstr(&impl->intern, segs[i]);
        if (ids[i] == EG_STR_NONE) {
            free(ids);
            return false;
        }
    }

    if (is_glob) {
        ok = eg_push_use_raw(impl, in_mod, vis, EG_USE_GLOB, leading_colon, ids, seg_count, EG_STR_NONE);
        free(ids);
        return ok;
    }

    if (eg_is_path_keyword(impl, ids[seg_count - 1u])) {
        free(ids);
        return false;
    }

    if (alias_or_null != NULL && alias_or_null[0] != '\0') {
        alias_id = eg_intern_cstr(&impl->intern, alias_or_null);
        if (alias_id == EG_STR_NONE || eg_is_path_keyword(impl, alias_id)) {
            free(ids);
            return false;
        }
    } else {
        alias_id = ids[seg_count - 1u];
    }

    ok = eg_push_use_raw(impl, in_mod, vis, EG_USE_ITEM, leading_colon, ids, seg_count, alias_id);
    free(ids);
    return ok;
}

bool mb_eg_add_use_tree(
    MbExportGraph *g,
    MbModId in_mod,
    MbVis vis,
    bool leading_colon,
    const char *const *prefix_segs,
    size_t prefix_count,
    const MbEgUseTreeItem *items,
    size_t item_count
) {
    const char **buf = NULL;
    size_t saved_count;
    size_t i;
    bool all_ok = true;

    if (g == NULL || g->impl == NULL || items == NULL || item_count == 0u) {
        return false;
    }
    if (prefix_count > 0u && prefix_segs == NULL) {
        return false;
    }
    if (prefix_count > SIZE_MAX / sizeof(const char *) - 1u || item_count > SIZE_MAX / sizeof(*items)) {
        return false;
    }

    saved_count = g->impl->use_count;
    buf = (const char **)malloc((prefix_count + 1u) * sizeof(const char *));
    if (buf == NULL) {
        return false;
    }
    for (i = 0u; i < prefix_count; ++i) {
        buf[i] = prefix_segs[i];
    }

    for (i = 0u; i < item_count; ++i) {
        const MbEgUseTreeItem *it = &items[i];
        if (it->kind == MB_EG_USE_SELF) {
            if (prefix_count == 0u ||
                !mb_eg_add_use_self(g, in_mod, vis, leading_colon, prefix_segs, prefix_count, it->alias_or_null)) {
                all_ok = false;
                break;
            }
        } else if (it->kind == MB_EG_USE_GLOB) {
            if (prefix_count == 0u || it->alias_or_null != NULL ||
                !mb_eg_add_use(g, in_mod, vis, leading_colon, prefix_segs, prefix_count, NULL, true)) {
                all_ok = false;
                break;
            }
        } else if (it->kind == MB_EG_USE_NAME) {
            if (it->name == NULL || it->name[0] == '\0') {
                all_ok = false;
                break;
            }
            buf[prefix_count] = it->name;
            if (!mb_eg_add_use(g, in_mod, vis, leading_colon, buf, prefix_count + 1u, it->alias_or_null, false)) {
                all_ok = false;
                break;
            }
        } else {
            all_ok = false;
            break;
        }
    }

    free(buf);
    if (!all_ok) {
        eg_truncate_uses(g->impl, saved_count);
    }
    return all_ok;
}

/* =========================================================================
 * Rust `use` Path-Expression String Parser (supports nested `{...}` trees)
 * ========================================================================= */

typedef struct EgUseParser {
    MbExportGraphImpl *impl;
    MbModId in_mod;
    MbVis vis;
    const char *src;
    size_t pos;
    size_t len;
    bool commit; /* Pass 1 validates syntax; Pass 2 commits entries */
} EgUseParser;

static void eg_up_skip_ws(EgUseParser *p) {
    while (p->pos < p->len && eg_is_space(p->src[p->pos])) {
        p->pos += 1u;
    }
}

static bool eg_up_consume_colons(EgUseParser *p) {
    eg_up_skip_ws(p);
    if (p->pos + 1u < p->len && p->src[p->pos] == ':' && p->src[p->pos + 1u] == ':') {
        p->pos += 2u;
        return true;
    }
    return false;
}

static bool eg_up_read_ident(EgUseParser *p, const char **out_start, size_t *out_len) {
    size_t start;
    eg_up_skip_ws(p);
    if (p->pos >= p->len || !eg_is_ident_start(p->src[p->pos])) {
        return false;
    }
    start = p->pos;
    p->pos += 1u;
    while (p->pos < p->len && eg_is_ident_cont(p->src[p->pos])) {
        p->pos += 1u;
    }
    *out_start = p->src + start;
    *out_len = p->pos - start;
    return true;
}

static bool eg_up_peek_as(EgUseParser *p) {
    size_t save = p->pos;
    const char *s;
    size_t l;
    bool ok = eg_up_read_ident(p, &s, &l) && l == 2u && s[0] == 'a' && s[1] == 's';
    p->pos = save;
    return ok;
}

static bool eg_up_parse_tree(
    EgUseParser *p,
    bool leading_colon,
    EgStrId *prefix,
    size_t prefix_len,
    size_t prefix_cap,
    uint32_t depth
) {
    size_t seg_count = prefix_len;
    bool lc = leading_colon;

    if (depth > EG_MAX_USE_DEPTH) {
        return false;
    }

    eg_up_skip_ws(p);

    if (seg_count == 0u && eg_up_consume_colons(p)) {
        lc = true;
        eg_up_skip_ws(p);
    }

    /* Check for immediate `{...}` or `*` at start of subtree */
    if (p->pos < p->len && p->src[p->pos] == '{') {
        p->pos += 1u;
        eg_up_skip_ws(p);
        if (p->pos < p->len && p->src[p->pos] == '}') {
            p->pos += 1u;
            return true; /* Empty `{}` is a valid no-op in Rust */
        }
        for (;;) {
            if (!eg_up_parse_tree(p, lc, prefix, seg_count, prefix_cap, depth + 1u)) {
                return false;
            }
            eg_up_skip_ws(p);
            if (p->pos < p->len && p->src[p->pos] == ',') {
                p->pos += 1u;
                eg_up_skip_ws(p);
                if (p->pos < p->len && p->src[p->pos] == '}') {
                    p->pos += 1u;
                    return true;
                }
                continue;
            }
            if (p->pos < p->len && p->src[p->pos] == '}') {
                p->pos += 1u;
                return true;
            }
            return false;
        }
    }

    if (p->pos < p->len && p->src[p->pos] == '*') {
        if (seg_count == 0u) {
            return false;
        }
        p->pos += 1u;
        if (p->commit) {
            if (!eg_push_use_raw(p->impl, p->in_mod, p->vis, EG_USE_GLOB, lc, prefix, seg_count, EG_STR_NONE)) {
                return false;
            }
        }
        return true;
    }

    /* Parse one or more `::`-separated segments */
    for (;;) {
        const char *seg_s = NULL;
        size_t seg_l = 0u;
        EgStrId sid;

        if (!eg_up_read_ident(p, &seg_s, &seg_l)) {
            return false;
        }
        if (seg_count >= prefix_cap) {
            return false;
        }

        if (p->commit) {
            sid = eg_intern_add(&p->impl->intern, seg_s, seg_l);
            if (sid == EG_STR_NONE) {
                return false;
            }
        } else {
            /* Dry-run validation: track keyword identity without mutating interner */
            if (seg_l == 4u && memcmp(seg_s, "self", 4u) == 0) {
                sid = p->impl->kw_self;
            } else if (seg_l == 5u && memcmp(seg_s, "crate", 5u) == 0) {
                sid = p->impl->kw_crate;
            } else if (seg_l == 5u && memcmp(seg_s, "super", 5u) == 0) {
                sid = p->impl->kw_super;
            } else {
                sid = EG_STR_NONE;
            }
        }
        prefix[seg_count] = sid;
        seg_count += 1u;

        if (eg_up_consume_colons(p)) {
            eg_up_skip_ws(p);
            if (p->pos < p->len && p->src[p->pos] == '*') {
                p->pos += 1u;
                if (p->commit) {
                    if (!eg_push_use_raw(p->impl, p->in_mod, p->vis, EG_USE_GLOB, lc, prefix, seg_count, EG_STR_NONE)) {
                        return false;
                    }
                }
                return true;
            }
            if (p->pos < p->len && p->src[p->pos] == '{') {
                p->pos += 1u;
                eg_up_skip_ws(p);
                if (p->pos < p->len && p->src[p->pos] == '}') {
                    p->pos += 1u;
                    return true;
                }
                for (;;) {
                    if (!eg_up_parse_tree(p, lc, prefix, seg_count, prefix_cap, depth + 1u)) {
                        return false;
                    }
                    eg_up_skip_ws(p);
                    if (p->pos < p->len && p->src[p->pos] == ',') {
                        p->pos += 1u;
                        eg_up_skip_ws(p);
                        if (p->pos < p->len && p->src[p->pos] == '}') {
                            p->pos += 1u;
                            return true;
                        }
                        continue;
                    }
                    if (p->pos < p->len && p->src[p->pos] == '}') {
                        p->pos += 1u;
                        return true;
                    }
                    return false;
                }
            }
            continue;
        }
        break;
    }

    /* Optional `as <alias>` */
    {
        bool has_alias = false;
        const char *al_s = NULL;
        size_t al_l = 0u;
        EgStrId alias_id = EG_STR_NONE;
        bool is_self_leaf = (seg_count >= 2u && prefix[seg_count - 1u] == p->impl->kw_self);

        if (eg_up_peek_as(p)) {
            const char *kw_s;
            size_t kw_l;
            (void)eg_up_read_ident(p, &kw_s, &kw_l);
            if (!eg_up_read_ident(p, &al_s, &al_l)) {
                return false;
            }
            if ((al_l == 5u && memcmp(al_s, "crate", 5u) == 0) ||
                (al_l == 4u && memcmp(al_s, "self", 4u) == 0) ||
                (al_l == 5u && memcmp(al_s, "super", 5u) == 0) ||
                (al_l == 2u && memcmp(al_s, "as", 2u) == 0)) {
                return false;
            }
            has_alias = true;
            if (p->commit) {
                alias_id = eg_intern_add(&p->impl->intern, al_s, al_l);
                if (alias_id == EG_STR_NONE) {
                    return false;
                }
            }
        }

        if (is_self_leaf) {
            if (!has_alias && eg_is_path_keyword(p->impl, prefix[seg_count - 2u])) {
                return false;
            }
            if (p->commit) {
                EgStrId bound = has_alias ? alias_id : prefix[seg_count - 2u];
                if (!eg_push_use_raw(p->impl, p->in_mod, p->vis, EG_USE_SELF, lc, prefix, seg_count - 1u, bound)) {
                    return false;
                }
            }
            return true;
        }

        if (eg_is_path_keyword(p->impl, prefix[seg_count - 1u])) {
            return false;
        }

        if (p->commit) {
            EgStrId bound = has_alias ? alias_id : prefix[seg_count - 1u];
            if (!eg_push_use_raw(p->impl, p->in_mod, p->vis, EG_USE_ITEM, lc, prefix, seg_count, bound)) {
                return false;
            }
        }
        return true;
    }
}

bool mb_eg_add_use_str(
    MbExportGraph *g,
    MbModId in_mod,
    MbVis vis,
    const char *use_path_expr
) {
    EgUseParser parser;
    EgStrId prefix_buf[64];
    size_t saved_count;
    int pass;

    if (g == NULL || g->impl == NULL || use_path_expr == NULL) {
        return false;
    }
    if (in_mod == MB_MOD_NONE || (size_t)in_mod >= g->impl->mod_count) {
        return false;
    }

    saved_count = g->impl->use_count;
    for (pass = 0; pass < 2; ++pass) {
        parser.impl = g->impl;
        parser.in_mod = in_mod;
        parser.vis = vis;
        parser.src = use_path_expr;
        parser.pos = 0u;
        parser.len = strlen(use_path_expr);
        parser.commit = (pass == 1);

        if (!eg_up_parse_tree(&parser, false, prefix_buf, 0u, 64u, 0u)) {
            eg_truncate_uses(g->impl, saved_count);
            return false;
        }
        eg_up_skip_ws(&parser);
        if (parser.pos < parser.len && parser.src[parser.pos] == ';') {
            parser.pos += 1u;
            eg_up_skip_ws(&parser);
        }
        if (parser.pos != parser.len) {
            eg_truncate_uses(g->impl, saved_count);
            return false;
        }
    }
    return true;
}

/* =========================================================================
 * Deterministic Fixed-Point Solver
 * ========================================================================= */

static bool eg_propagate_slot_glob(
    const MbExportGraphImpl *g,
    const EgImportTable *src_imports,
    EgImportTable *dst_imports,
    MbModId in_mod,
    EgVisScope use_vis,
    MbModId target_mod,
    EgStrId name_id,
    uint8_t ns,
    bool *out_oom
) {
    EgCandVec cands;
    MbEgResStatus st;
    const EgCand *arr;
    size_t k;
    EgImportSlot *dst_slot;

    eg_cand_vec_init(&cands);
    st = eg_lookup_slot(g, src_imports, target_mod, name_id, ns, in_mod, &cands);
    if (cands.oom) {
        *out_oom = true;
        eg_cand_vec_free(&cands);
        return false;
    }
    if (st != MB_EG_RES_OK && st != MB_EG_RES_AMBIGUOUS) {
        eg_cand_vec_free(&cands);
        return false;
    }

    dst_slot = eg_import_table_get_or_add(&dst_imports[in_mod], name_id, ns);
    if (dst_slot == NULL) {
        *out_oom = true;
        eg_cand_vec_free(&cands);
        return false;
    }

    arr = eg_cand_vec_data(&cands);
    for (k = 0u; k < cands.count; ++k) {
        EgVisScope eff_vis = eg_vis_min(g, use_vis, arr[k].vis);
        if (!eg_layer_insert(g, &dst_slot->glob_use, arr[k].def_id, arr[k].item_idx, eff_vis)) {
            *out_oom = true;
            eg_cand_vec_free(&cands);
            return false;
        }
    }

    eg_cand_vec_free(&cands);
    return true;
}

static bool eg_eval_one_use(
    const MbExportGraphImpl *g,
    const EgImportTable *src_imports,
    EgImportTable *dst_imports,
    const EgUse *u,
    bool *out_oom
) {
    EgVisScope use_vis = eg_make_vis_scope(g, u->in_mod, u->vis);

    if (u->kind == EG_USE_GLOB) {
        EgModTarget mt = eg_resolve_mod_prefix(
            g, src_imports, u->in_mod, u->leading_colon, u->segs, u->seg_count
        );
        const EgDirectTable *dt;
        const EgImportTable *it;
        size_t i;

        if (mt.status != MB_EG_RES_OK || mt.mod_id == MB_MOD_NONE) {
            return false;
        }

        dt = &g->direct_tables[mt.mod_id];
        for (i = 0u; i < dt->count; ++i) {
            (void)eg_propagate_slot_glob(
                g, src_imports, dst_imports, u->in_mod, use_vis,
                mt.mod_id, dt->slots[i].name_id, dt->slots[i].ns, out_oom
            );
            if (*out_oom) {
                return false;
            }
        }

        it = &src_imports[mt.mod_id];
        for (i = 0u; i < it->count; ++i) {
            EgStrId nid = it->slots[i].name_id;
            uint8_t ns = it->slots[i].ns;
            if (eg_direct_table_find(dt, nid, ns) != NULL) {
                continue; /* Already handled via direct_tables pass */
            }
            (void)eg_propagate_slot_glob(
                g, src_imports, dst_imports, u->in_mod, use_vis,
                mt.mod_id, nid, ns, out_oom
            );
            if (*out_oom) {
                return false;
            }
        }
        return true;
    }

    if (u->kind == EG_USE_SELF) {
        EgModTarget mt = eg_resolve_mod_prefix(
            g, src_imports, u->in_mod, u->leading_colon, u->segs, u->seg_count
        );
        EgImportSlot *dst_slot;
        EgVisScope eff_vis;

        if (mt.status != MB_EG_RES_OK || mt.item_idx == EG_ITEM_NONE) {
            return false;
        }
        if (u->alias_id == g->kw_underscore) {
            return true;
        }
        dst_slot = eg_import_table_get_or_add(&dst_imports[u->in_mod], u->alias_id, (uint8_t)MB_NS_TYPE);
        if (dst_slot == NULL) {
            *out_oom = true;
            return false;
        }
        eff_vis = eg_vis_min(g, use_vis, mt.vis);
        if (!eg_layer_insert(g, &dst_slot->explicit_use, g->items[mt.item_idx].def_id, mt.item_idx, eff_vis)) {
            *out_oom = true;
            return false;
        }
        return true;
    }

    /* EG_USE_ITEM */
    if (u->seg_count == 1u) {
        MbCrateId from_crate = g->mods[u->in_mod].crate_id;
        bool resolved_any = false;

        if (u->leading_colon) {
            MbCrateId ext = eg_find_extern_crate(g, from_crate, u->segs[0]);
            if (ext == MB_CRATE_NONE) {
                return false;
            }
            if (u->alias_id != g->kw_underscore) {
                MbModId rmod = g->crates[ext].root_mod;
                uint32_t ritem = g->mods[rmod].self_item_idx;
                EgImportSlot *dst_slot = eg_import_table_get_or_add(
                    &dst_imports[u->in_mod], u->alias_id, (uint8_t)MB_NS_TYPE
                );
                if (dst_slot == NULL) {
                    *out_oom = true;
                    return false;
                }
                if (!eg_layer_insert(g, &dst_slot->explicit_use, g->items[ritem].def_id, ritem, use_vis)) {
                    *out_oom = true;
                    return false;
                }
            }
            return true;
        }

        /* Try local namespaces in in_mod first */
        {
            uint8_t ns;
            bool type_found_or_blocked = false;
            for (ns = 0u; ns < (uint8_t)MB_NS_COUNT; ++ns) {
                EgCandVec cands;
                MbEgResStatus st;
                eg_cand_vec_init(&cands);
                st = eg_lookup_slot(g, src_imports, u->in_mod, u->segs[0], ns, u->in_mod, &cands);
                if (cands.oom) {
                    *out_oom = true;
                    eg_cand_vec_free(&cands);
                    return false;
                }
                if (ns == (uint8_t)MB_NS_TYPE && st != MB_EG_RES_NOT_FOUND) {
                    type_found_or_blocked = true;
                }
                if (st == MB_EG_RES_OK || st == MB_EG_RES_AMBIGUOUS) {
                    const EgCand *arr = eg_cand_vec_data(&cands);
                    resolved_any = true;
                    if (u->alias_id == g->kw_underscore) {
                        if (ns == (uint8_t)MB_NS_TYPE && cands.count == 1u &&
                            g->items[arr[0].item_idx].kind == MB_SYM_TRAIT) {
                            if (!eg_import_table_add_unnamed_trait(g, &dst_imports[u->in_mod], arr[0].item_idx)) {
                                *out_oom = true;
                                eg_cand_vec_free(&cands);
                                return false;
                            }
                        }
                    } else {
                        size_t k;
                        EgImportSlot *dst_slot = eg_import_table_get_or_add(
                            &dst_imports[u->in_mod], u->alias_id, ns
                        );
                        if (dst_slot == NULL) {
                            *out_oom = true;
                            eg_cand_vec_free(&cands);
                            return false;
                        }
                        for (k = 0u; k < cands.count; ++k) {
                            EgVisScope eff_vis = eg_vis_min(g, use_vis, arr[k].vis);
                            if (!eg_layer_insert(
                                    g, &dst_slot->explicit_use, arr[k].def_id, arr[k].item_idx, eff_vis
                                )) {
                                *out_oom = true;
                                eg_cand_vec_free(&cands);
                                return false;
                            }
                        }
                    }
                }
                eg_cand_vec_free(&cands);
            }

            /* Extern crate fallback in TYPE namespace if not shadowed locally */
            if (!type_found_or_blocked) {
                MbCrateId ext = eg_find_extern_crate(g, from_crate, u->segs[0]);
                if (ext != MB_CRATE_NONE) {
                    resolved_any = true;
                    if (u->alias_id != g->kw_underscore) {
                        MbModId rmod = g->crates[ext].root_mod;
                        uint32_t ritem = g->mods[rmod].self_item_idx;
                        EgImportSlot *dst_slot = eg_import_table_get_or_add(
                            &dst_imports[u->in_mod], u->alias_id, (uint8_t)MB_NS_TYPE
                        );
                        if (dst_slot == NULL) {
                            *out_oom = true;
                            return false;
                        }
                        if (!eg_layer_insert(
                                g, &dst_slot->explicit_use, g->items[ritem].def_id, ritem, use_vis
                            )) {
                            *out_oom = true;
                            return false;
                        }
                    }
                }
            }
        }
        return resolved_any;
    }

    /* Multi-segment EG_USE_ITEM: resolve prefix -> lookup leaf in all 3 namespaces */
    {
        EgModTarget mt = eg_resolve_mod_prefix(
            g, src_imports, u->in_mod, u->leading_colon, u->segs, u->seg_count - 1u
        );
        EgStrId leaf_id = u->segs[u->seg_count - 1u];
        uint8_t ns;
        bool resolved_any = false;

        if (mt.status != MB_EG_RES_OK || mt.mod_id == MB_MOD_NONE) {
            return false;
        }

        for (ns = 0u; ns < (uint8_t)MB_NS_COUNT; ++ns) {
            EgCandVec cands;
            MbEgResStatus st;
            eg_cand_vec_init(&cands);
            st = eg_lookup_slot(g, src_imports, mt.mod_id, leaf_id, ns, u->in_mod, &cands);
            if (cands.oom) {
                *out_oom = true;
                eg_cand_vec_free(&cands);
                return false;
            }
            if (st == MB_EG_RES_OK || st == MB_EG_RES_AMBIGUOUS) {
                const EgCand *arr = eg_cand_vec_data(&cands);
                resolved_any = true;
                if (u->alias_id == g->kw_underscore) {
                    if (ns == (uint8_t)MB_NS_TYPE && cands.count == 1u &&
                        g->items[arr[0].item_idx].kind == MB_SYM_TRAIT) {
                        if (!eg_import_table_add_unnamed_trait(g, &dst_imports[u->in_mod], arr[0].item_idx)) {
                            *out_oom = true;
                            eg_cand_vec_free(&cands);
                            return false;
                        }
                    }
                } else {
                    size_t k;
                    EgImportSlot *dst_slot = eg_import_table_get_or_add(
                        &dst_imports[u->in_mod], u->alias_id, ns
                    );
                    if (dst_slot == NULL) {
                        *out_oom = true;
                        eg_cand_vec_free(&cands);
                        return false;
                    }
                    for (k = 0u; k < cands.count; ++k) {
                        EgVisScope eff_vis = eg_vis_min(g, use_vis, arr[k].vis);
                        if (!eg_layer_insert(
                                g, &dst_slot->explicit_use, arr[k].def_id, arr[k].item_idx, eff_vis
                            )) {
                            *out_oom = true;
                            eg_cand_vec_free(&cands);
                            return false;
                        }
                    }
                }
            }
            eg_cand_vec_free(&cands);
        }
        return resolved_any;
    }
}

static size_t eg_count_ambiguous_slots(const MbExportGraphImpl *g) {
    size_t total = 0u;
    size_t m;
    for (m = 0u; m < g->mod_count; ++m) {
        const EgDirectTable *dt = &g->direct_tables[m];
        const EgImportTable *it = &g->import_tables[m];
        size_t i;
        for (i = 0u; i < dt->count; ++i) {
            EgCandVec cands;
            MbEgResStatus st;
            eg_cand_vec_init(&cands);
            st = eg_lookup_slot(
                g, g->import_tables, (MbModId)m, dt->slots[i].name_id, dt->slots[i].ns, (MbModId)m, &cands
            );
            if (st == MB_EG_RES_AMBIGUOUS) {
                total += 1u;
            }
            eg_cand_vec_free(&cands);
        }
        for (i = 0u; i < it->count; ++i) {
            EgStrId nid = it->slots[i].name_id;
            uint8_t ns = it->slots[i].ns;
            EgCandVec cands;
            MbEgResStatus st;
            if (eg_direct_table_find(dt, nid, ns) != NULL) {
                continue;
            }
            eg_cand_vec_init(&cands);
            st = eg_lookup_slot(g, g->import_tables, (MbModId)m, nid, ns, (MbModId)m, &cands);
            if (st == MB_EG_RES_AMBIGUOUS) {
                total += 1u;
            }
            eg_cand_vec_free(&cands);
        }
    }
    return total;
}

MbEgSolveStats mb_eg_solve(MbExportGraph *g) {
    MbEgSolveStats stats;
    MbExportGraphImpl *impl;
    EgImportTable *scratch = NULL;
    size_t m;
    uint32_t round;
    uint32_t clean_limit;

    memset(&stats, 0, sizeof(stats));
    if (g == NULL || g->impl == NULL) {
        return stats;
    }
    impl = g->impl;
    stats.total_uses = impl->use_count;

    /* Reset current import tables for fresh deterministic solve */
    for (m = 0u; m < impl->mod_count; ++m) {
        eg_import_table_clear(&impl->import_tables[m]);
    }

    if (impl->mod_count == 0u || impl->use_count == 0u) {
        stats.converged = true;
        stats.ambiguous_slots = eg_count_ambiguous_slots(impl);
        return stats;
    }

    /* Either buffer can become the live table after a round. */
    scratch = (EgImportTable *)calloc(impl->mod_cap, sizeof(EgImportTable));
    if (scratch == NULL) {
        stats.oom = true;
        return stats;
    }

    clean_limit = EG_MAX_CLEAN_ROUNDS;
    if (impl->mod_count < clean_limit && impl->use_count < clean_limit &&
        impl->mod_count + impl->use_count + 8u < clean_limit) {
        clean_limit = (uint32_t)(impl->mod_count + impl->use_count + 8u);
    }

    for (round = 0u; round < EG_MAX_TOTAL_ROUNDS; ++round) {
        bool monotone_mode = (round >= clean_limit);
        bool same = true;
        size_t resolved_this_round = 0u;
        size_t u_idx;

        for (m = 0u; m < impl->mod_count; ++m) {
            eg_import_table_clear(&scratch[m]);
            if (monotone_mode) {
                if (!eg_import_table_merge_from(impl, &scratch[m], &impl->import_tables[m])) {
                    stats.oom = true;
                    break;
                }
            }
        }
        if (stats.oom) {
            break;
        }
        if (monotone_mode) {
            stats.cycle_breaks += 1u;
        }

        for (u_idx = 0u; u_idx < impl->use_count; ++u_idx) {
            if (eg_eval_one_use(impl, impl->import_tables, scratch, &impl->uses[u_idx], &stats.oom)) {
                resolved_this_round += 1u;
            }
            if (stats.oom) {
                break;
            }
        }
        if (stats.oom) {
            break;
        }

        for (m = 0u; m < impl->mod_count; ++m) {
            if (!eg_import_table_eq(&impl->import_tables[m], &scratch[m])) {
                same = false;
                break;
            }
        }

        /* Swap scratch into impl->import_tables */
        {
            EgImportTable *tmp = impl->import_tables;
            impl->import_tables = scratch;
            scratch = tmp;
        }

        stats.iterations = round + 1u;
        stats.resolved_uses = resolved_this_round;
        stats.unresolved_uses = impl->use_count - resolved_this_round;

        if (same) {
            stats.converged = true;
            break;
        }
    }

    for (m = 0u; m < impl->mod_count; ++m) {
        eg_import_table_free(&scratch[m]);
    }
    free(scratch);

    stats.ambiguous_slots = eg_count_ambiguous_slots(impl);
    return stats;
}

/* =========================================================================
 * O(1)-Per-Segment Path Resolution Queries (const-safe)
 * ========================================================================= */

static MbEgResolveResult eg_empty_res(MbEgResStatus st, size_t failed_seg) {
    MbEgResolveResult r;
    memset(&r, 0, sizeof(r));
    r.status = st;
    r.def_id = MB_DEF_NONE;
    r.ambig_def_id = MB_DEF_NONE;
    r.crate_id = MB_CRATE_NONE;
    r.owner_mod = MB_MOD_NONE;
    r.target_mod = MB_MOD_NONE;
    r.failed_seg_idx = failed_seg;
    return r;
}

static MbEgResolveResult eg_fill_res_from_item(
    const MbExportGraphImpl *g,
    uint32_t item_idx,
    MbNamespace ns,
    uint8_t matched_mask
) {
    const EgItem *it = &g->items[item_idx];
    MbEgResolveResult r;
    memset(&r, 0, sizeof(r));
    r.status = MB_EG_RES_OK;
    r.def_id = it->def_id;
    r.ambig_def_id = MB_DEF_NONE;
    r.crate_id = it->crate_id;
    r.owner_mod = it->owner_mod;
    r.target_mod = it->target_mod;
    r.kind = it->kind;
    r.resolved_ns = ns;
    r.matched_ns_mask = matched_mask;
    r.name = eg_str_get(&g->intern, it->name_id);
    r.c_symbol = eg_str_get(&g->intern, it->c_symbol_id);
    return r;
}

static MbEgResolveResult eg_resolve_ids_single_ns(
    const MbExportGraphImpl *g,
    MbModId from_mod,
    bool leading_colon,
    const EgStrId *segs,
    size_t seg_count,
    MbNamespace ns
) {
    MbCrateId from_crate;

    if (from_mod == MB_MOD_NONE || (size_t)from_mod >= g->mod_count || seg_count == 0u) {
        return eg_empty_res(MB_EG_RES_INVALID_PATH, 0u);
    }
    from_crate = g->mods[from_mod].crate_id;

    if (seg_count == 1u) {
        EgStrId s0 = segs[0];
        if (s0 == EG_STR_NONE) {
            return eg_empty_res(MB_EG_RES_NOT_FOUND, 0u);
        }

        if (leading_colon) {
            MbCrateId ext;
            if (ns != MB_NS_TYPE) {
                return eg_empty_res(MB_EG_RES_NOT_FOUND, 0u);
            }
            if (eg_is_path_keyword(g, s0)) {
                return eg_empty_res(MB_EG_RES_INVALID_PATH, 0u);
            }
            ext = eg_find_extern_crate(g, from_crate, s0);
            if (ext == MB_CRATE_NONE) {
                return eg_empty_res(MB_EG_RES_NOT_FOUND, 0u);
            }
            return eg_fill_res_from_item(
                g, g->mods[g->crates[ext].root_mod].self_item_idx, MB_NS_TYPE, MB_NS_MASK_TYPE
            );
        }

        if (s0 == g->kw_crate) {
            if (ns != MB_NS_TYPE) {
                return eg_empty_res(MB_EG_RES_NOT_FOUND, 0u);
            }
            return eg_fill_res_from_item(
                g, g->mods[g->crates[from_crate].root_mod].self_item_idx, MB_NS_TYPE, MB_NS_MASK_TYPE
            );
        }
        if (s0 == g->kw_self) {
            if (ns != MB_NS_TYPE || g->mods[from_mod].self_item_idx == EG_ITEM_NONE) {
                return eg_empty_res(MB_EG_RES_NOT_FOUND, 0u);
            }
            return eg_fill_res_from_item(
                g, g->mods[from_mod].self_item_idx, MB_NS_TYPE, MB_NS_MASK_TYPE
            );
        }
        if (s0 == g->kw_super) {
            MbModId parent = g->mods[from_mod].parent_mod;
            if (parent == MB_MOD_NONE) {
                return eg_empty_res(MB_EG_RES_INVALID_PATH, 0u);
            }
            if (ns != MB_NS_TYPE || g->mods[parent].self_item_idx == EG_ITEM_NONE) {
                return eg_empty_res(MB_EG_RES_NOT_FOUND, 0u);
            }
            return eg_fill_res_from_item(
                g, g->mods[parent].self_item_idx, MB_NS_TYPE, MB_NS_MASK_TYPE
            );
        }

        {
            EgCandVec cands;
            MbEgResStatus st;
            eg_cand_vec_init(&cands);
            st = eg_lookup_slot(g, g->import_tables, from_mod, s0, (uint8_t)ns, from_mod, &cands);
            if (st == MB_EG_RES_OK) {
                uint32_t iidx = eg_cand_vec_data(&cands)[0].item_idx;
                eg_cand_vec_free(&cands);
                return eg_fill_res_from_item(g, iidx, ns, (uint8_t)(1u << (unsigned)ns));
            }
            if (st == MB_EG_RES_AMBIGUOUS) {
                const EgCand *arr = eg_cand_vec_data(&cands);
                MbEgResolveResult r = eg_empty_res(MB_EG_RES_AMBIGUOUS, 0u);
                r.def_id = arr[0].def_id;
                r.ambig_def_id = arr[1].def_id;
                r.resolved_ns = ns;
                eg_cand_vec_free(&cands);
                return r;
            }
            eg_cand_vec_free(&cands);
            if (st == MB_EG_RES_PRIVATE) {
                return eg_empty_res(MB_EG_RES_PRIVATE, 0u);
            }
            if (ns == MB_NS_TYPE) {
                MbCrateId ext = eg_find_extern_crate(g, from_crate, s0);
                if (ext != MB_CRATE_NONE) {
                    return eg_fill_res_from_item(
                        g, g->mods[g->crates[ext].root_mod].self_item_idx, MB_NS_TYPE, MB_NS_MASK_TYPE
                    );
                }
            }
            return eg_empty_res(MB_EG_RES_NOT_FOUND, 0u);
        }
    }

    /* Multi-segment path: resolve prefix in TYPE, then look up leaf in `ns` */
    {
        EgStrId leaf = segs[seg_count - 1u];
        EgModTarget mt;
        EgCandVec cands;
        MbEgResStatus st;

        /* Special case: chained `super::super` ending on `super` */
        if (leaf == g->kw_super) {
            mt = eg_resolve_mod_prefix(g, g->import_tables, from_mod, leading_colon, segs, seg_count);
            if (mt.status != MB_EG_RES_OK) {
                MbEgResolveResult r = eg_empty_res(mt.status, mt.failed_seg_idx);
                r.ambig_def_id = mt.ambig_def_id;
                return r;
            }
            if (ns != MB_NS_TYPE || mt.item_idx == EG_ITEM_NONE) {
                return eg_empty_res(MB_EG_RES_NOT_FOUND, seg_count - 1u);
            }
            return eg_fill_res_from_item(g, mt.item_idx, MB_NS_TYPE, MB_NS_MASK_TYPE);
        }

        mt = eg_resolve_mod_prefix(g, g->import_tables, from_mod, leading_colon, segs, seg_count - 1u);
        if (mt.status != MB_EG_RES_OK) {
            MbEgResolveResult r = eg_empty_res(mt.status, mt.failed_seg_idx);
            r.ambig_def_id = mt.ambig_def_id;
            return r;
        }
        if (leaf == g->kw_crate || leaf == g->kw_self) {
            return eg_empty_res(MB_EG_RES_INVALID_PATH, seg_count - 1u);
        }
        if (leaf == EG_STR_NONE) {
            return eg_empty_res(MB_EG_RES_NOT_FOUND, seg_count - 1u);
        }

        eg_cand_vec_init(&cands);
        st = eg_lookup_slot(g, g->import_tables, mt.mod_id, leaf, (uint8_t)ns, from_mod, &cands);
        if (st == MB_EG_RES_OK) {
            uint32_t iidx = eg_cand_vec_data(&cands)[0].item_idx;
            eg_cand_vec_free(&cands);
            return eg_fill_res_from_item(g, iidx, ns, (uint8_t)(1u << (unsigned)ns));
        }
        if (st == MB_EG_RES_AMBIGUOUS) {
            const EgCand *arr = eg_cand_vec_data(&cands);
            MbEgResolveResult r = eg_empty_res(MB_EG_RES_AMBIGUOUS, seg_count - 1u);
            r.def_id = arr[0].def_id;
            r.ambig_def_id = arr[1].def_id;
            r.resolved_ns = ns;
            eg_cand_vec_free(&cands);
            return r;
        }
        eg_cand_vec_free(&cands);
        return eg_empty_res(st, seg_count - 1u);
    }
}

static bool eg_lookup_seg_ids(
    const MbExportGraphImpl *g,
    const char *const *segs,
    size_t seg_count,
    EgStrId *inline_buf,
    size_t inline_cap,
    EgStrId **out_ids
) {
    EgStrId *ids = inline_buf;
    size_t i;
    if (seg_count > SIZE_MAX / sizeof(*segs)) {
        return false;
    }
    if (seg_count > inline_cap) {
        if (seg_count > SIZE_MAX / sizeof(EgStrId)) {
            return false;
        }
        ids = (EgStrId *)malloc(seg_count * sizeof(EgStrId));
        if (ids == NULL) {
            return false;
        }
    }
    for (i = 0u; i < seg_count; ++i) {
        if (segs[i] == NULL || segs[i][0] == '\0') {
            if (ids != inline_buf) {
                free(ids);
            }
            return false;
        }
        ids[i] = eg_intern_find(&g->intern, segs[i], strlen(segs[i]));
    }
    *out_ids = ids;
    return true;
}

void mb_eg_resolve_path_all_ns(
    const MbExportGraph *g,
    MbModId from_mod,
    bool leading_colon,
    const char *const *segs,
    size_t seg_count,
    MbEgResolveResult out_per_ns[MB_NS_COUNT]
) {
    EgStrId inline_ids[32];
    EgStrId *ids = NULL;
    int ns;

    if (out_per_ns == NULL) {
        return;
    }
    if (g == NULL || g->impl == NULL || segs == NULL || seg_count == 0u) {
        for (ns = 0; ns < (int)MB_NS_COUNT; ++ns) {
            out_per_ns[ns] = eg_empty_res(MB_EG_RES_INVALID_PATH, 0u);
        }
        return;
    }
    if (!eg_lookup_seg_ids(g->impl, segs, seg_count, inline_ids, 32u, &ids)) {
        for (ns = 0; ns < (int)MB_NS_COUNT; ++ns) {
            out_per_ns[ns] = eg_empty_res(MB_EG_RES_INVALID_PATH, 0u);
        }
        return;
    }

    for (ns = 0; ns < (int)MB_NS_COUNT; ++ns) {
        out_per_ns[ns] = eg_resolve_ids_single_ns(
            g->impl, from_mod, leading_colon, ids, seg_count, (MbNamespace)ns
        );
    }

    if (ids != inline_ids) {
        free(ids);
    }
}

MbEgResolveResult mb_eg_resolve_path(
    const MbExportGraph *g,
    MbModId from_mod,
    bool leading_colon,
    const char *const *segs,
    size_t seg_count,
    uint8_t ns_mask
) {
    MbEgResolveResult per_ns[MB_NS_COUNT];
    uint8_t eff_mask = (ns_mask == 0u) ? MB_NS_MASK_ALL : (uint8_t)(ns_mask & MB_NS_MASK_ALL);
    bool have_ok = false;
    MbEgResolveResult best;
    bool have_priv = false;
    MbEgResolveResult priv_res;
    bool have_invalid = false;
    MbEgResolveResult inv_res;
    size_t first_not_found_seg = 0u;
    bool have_not_found = false;
    int ns;

    memset(&best, 0, sizeof(best));
    memset(&priv_res, 0, sizeof(priv_res));
    memset(&inv_res, 0, sizeof(inv_res));

    if (g == NULL || g->impl == NULL || segs == NULL || seg_count == 0u || eff_mask == 0u) {
        return eg_empty_res(MB_EG_RES_INVALID_PATH, 0u);
    }

    mb_eg_resolve_path_all_ns(g, from_mod, leading_colon, segs, seg_count, per_ns);

    for (ns = 0; ns < (int)MB_NS_COUNT; ++ns) {
        if ((eff_mask & (uint8_t)(1u << (unsigned)ns)) == 0u) {
            continue;
        }
        if (per_ns[ns].status == MB_EG_RES_AMBIGUOUS) {
            return per_ns[ns];
        }
        if (per_ns[ns].status == MB_EG_RES_OK) {
            if (!have_ok) {
                best = per_ns[ns];
                have_ok = true;
            } else if (best.def_id == per_ns[ns].def_id) {
                best.matched_ns_mask = (uint8_t)(best.matched_ns_mask | per_ns[ns].matched_ns_mask);
            } else {
                MbEgResolveResult amb = eg_empty_res(MB_EG_RES_AMBIGUOUS, seg_count - 1u);
                amb.def_id = best.def_id;
                amb.ambig_def_id = per_ns[ns].def_id;
                amb.resolved_ns = best.resolved_ns;
                return amb;
            }
        } else if (per_ns[ns].status == MB_EG_RES_PRIVATE && !have_priv) {
            priv_res = per_ns[ns];
            have_priv = true;
        } else if (per_ns[ns].status == MB_EG_RES_INVALID_PATH && !have_invalid) {
            inv_res = per_ns[ns];
            have_invalid = true;
        } else if (per_ns[ns].status == MB_EG_RES_NOT_FOUND && !have_not_found) {
            first_not_found_seg = per_ns[ns].failed_seg_idx;
            have_not_found = true;
        }
    }

    if (have_ok) {
        return best;
    }
    if (have_priv) {
        return priv_res;
    }
    if (have_invalid) {
        return inv_res;
    }
    return eg_empty_res(MB_EG_RES_NOT_FOUND, first_not_found_seg);
}

MbEgResolveResult mb_eg_resolve_path_str(
    const MbExportGraph *g,
    MbModId from_mod,
    const char *path_str,
    uint8_t ns_mask
) {
    char *copy;
    const char *segs[64];
    size_t seg_count = 0u;
    size_t len;
    size_t pos = 0u;
    bool leading_colon = false;
    MbEgResolveResult res;

    if (g == NULL || g->impl == NULL || path_str == NULL) {
        return eg_empty_res(MB_EG_RES_INVALID_PATH, 0u);
    }

    len = strlen(path_str);
    copy = eg_strndup_c99(path_str, len);
    if (copy == NULL) {
        return eg_empty_res(MB_EG_RES_INVALID_PATH, 0u);
    }

    while (pos < len && eg_is_space(copy[pos])) {
        pos += 1u;
    }
    while (len > pos && eg_is_space(copy[len - 1u])) {
        len -= 1u;
        copy[len] = '\0';
    }

    if (pos + 1u < len && copy[pos] == ':' && copy[pos + 1u] == ':') {
        leading_colon = true;
        pos += 2u;
    }

    if (pos >= len) {
        free(copy);
        return eg_empty_res(MB_EG_RES_INVALID_PATH, 0u);
    }

    for (;;) {
        size_t start;
        while (pos < len && eg_is_space(copy[pos])) {
            pos += 1u;
        }
        start = pos;
        if (pos >= len || !eg_is_ident_start(copy[pos])) {
            free(copy);
            return eg_empty_res(MB_EG_RES_INVALID_PATH, seg_count);
        }
        pos += 1u;
        while (pos < len && eg_is_ident_cont(copy[pos])) {
            pos += 1u;
        }
        if (seg_count >= 64u) {
            free(copy);
            return eg_empty_res(MB_EG_RES_INVALID_PATH, seg_count);
        }

        if (pos == len) {
            segs[seg_count++] = copy + start;
            break;
        }

        {
            size_t end = pos;
            while (pos < len && eg_is_space(copy[pos])) {
                pos += 1u;
            }
            if (pos + 1u < len && copy[pos] == ':' && copy[pos + 1u] == ':') {
                copy[end] = '\0';
                segs[seg_count++] = copy + start;
                pos += 2u;
                continue;
            }
            free(copy);
            return eg_empty_res(MB_EG_RES_INVALID_PATH, seg_count);
        }
    }

    res = mb_eg_resolve_path(g, from_mod, leading_colon, segs, seg_count, ns_mask);
    free(copy);
    return res;
}

/* =========================================================================
 * `mb_eg_list_in_scope_traits` & `mb_eg_list_mod_exports`
 * ========================================================================= */

static int eg_cmp_trait_entry(const void *pa, const void *pb) {
    const MbEgTraitEntry *a = (const MbEgTraitEntry *)pa;
    const MbEgTraitEntry *b = (const MbEgTraitEntry *)pb;
    if (a->def_id < b->def_id) {
        return -1;
    }
    if (a->def_id > b->def_id) {
        return 1;
    }
    return 0;
}

static bool eg_trait_vec_push_unique(
    MbEgTraitEntry **vec,
    size_t *count,
    size_t *cap,
    MbEgTraitEntry entry
) {
    size_t i;
    for (i = 0u; i < *count; ++i) {
        if ((*vec)[i].def_id == entry.def_id) {
            /* Prefer a named binding over anonymous "_" when both exist */
            if (strcmp((*vec)[i].bound_name, "_") == 0 && strcmp(entry.bound_name, "_") != 0) {
                (*vec)[i].bound_name = entry.bound_name;
            }
            return true;
        }
    }
    if (*count == *cap) {
        size_t next_cap = (*cap == 0u) ? 16u : (*cap * 2u);
        MbEgTraitEntry *nb;
        if (next_cap < *cap || next_cap > SIZE_MAX / sizeof(MbEgTraitEntry)) {
            return false;
        }
        nb = (MbEgTraitEntry *)realloc(*vec, next_cap * sizeof(MbEgTraitEntry));
        if (nb == NULL) {
            return false;
        }
        *vec = nb;
        *cap = next_cap;
    }
    (*vec)[*count] = entry;
    *count += 1u;
    return true;
}

size_t mb_eg_list_in_scope_traits(
    const MbExportGraph *g,
    MbModId from_mod,
    MbEgTraitEntry *out_entries,
    size_t out_cap
) {
    const MbExportGraphImpl *impl;
    const EgDirectTable *dt;
    const EgImportTable *it;
    MbEgTraitEntry *list = NULL;
    size_t count = 0u;
    size_t cap = 0u;
    size_t i;

    if (g == NULL || g->impl == NULL || from_mod == MB_MOD_NONE ||
        (size_t)from_mod >= g->impl->mod_count) {
        return 0u;
    }
    impl = g->impl;
    dt = &impl->direct_tables[from_mod];
    it = &impl->import_tables[from_mod];

    /* 1. Direct TYPE slots */
    for (i = 0u; i < dt->count; ++i) {
        EgCandVec cands;
        MbEgResStatus st;
        if (dt->slots[i].ns != (uint8_t)MB_NS_TYPE) {
            continue;
        }
        eg_cand_vec_init(&cands);
        st = eg_lookup_slot(
            impl, impl->import_tables, from_mod, dt->slots[i].name_id, (uint8_t)MB_NS_TYPE, from_mod, &cands
        );
        if (cands.oom) {
            eg_cand_vec_free(&cands);
            free(list);
            return 0u;
        }
        if (st == MB_EG_RES_OK || st == MB_EG_RES_AMBIGUOUS) {
            const EgCand *arr = eg_cand_vec_data(&cands);
            size_t k;
            for (k = 0u; k < cands.count; ++k) {
                const EgItem *item = &impl->items[arr[k].item_idx];
                if (item->kind == MB_SYM_TRAIT) {
                    MbEgTraitEntry te;
                    te.def_id = item->def_id;
                    te.crate_id = item->crate_id;
                    te.owner_mod = item->owner_mod;
                    te.name = eg_str_get(&impl->intern, item->name_id);
                    te.bound_name = eg_str_get(&impl->intern, dt->slots[i].name_id);
                    te.c_symbol = eg_str_get(&impl->intern, item->c_symbol_id);
                    if (!eg_trait_vec_push_unique(&list, &count, &cap, te)) {
                        eg_cand_vec_free(&cands);
                        free(list);
                        return 0u;
                    }
                }
            }
        }
        eg_cand_vec_free(&cands);
    }

    /* 2. Imported TYPE slots (explicit + unshadowed glob) */
    for (i = 0u; i < it->count; ++i) {
        EgCandVec cands;
        MbEgResStatus st;
        if (it->slots[i].ns != (uint8_t)MB_NS_TYPE) {
            continue;
        }
        if (eg_direct_table_find(dt, it->slots[i].name_id, (uint8_t)MB_NS_TYPE) != NULL) {
            continue;
        }
        eg_cand_vec_init(&cands);
        st = eg_lookup_slot(
            impl, impl->import_tables, from_mod, it->slots[i].name_id, (uint8_t)MB_NS_TYPE, from_mod, &cands
        );
        if (cands.oom) {
            eg_cand_vec_free(&cands);
            free(list);
            return 0u;
        }
        if (st == MB_EG_RES_OK || st == MB_EG_RES_AMBIGUOUS) {
            const EgCand *arr = eg_cand_vec_data(&cands);
            size_t k;
            for (k = 0u; k < cands.count; ++k) {
                const EgItem *item = &impl->items[arr[k].item_idx];
                if (item->kind == MB_SYM_TRAIT) {
                    MbEgTraitEntry te;
                    te.def_id = item->def_id;
                    te.crate_id = item->crate_id;
                    te.owner_mod = item->owner_mod;
                    te.name = eg_str_get(&impl->intern, item->name_id);
                    te.bound_name = eg_str_get(&impl->intern, it->slots[i].name_id);
                    te.c_symbol = eg_str_get(&impl->intern, item->c_symbol_id);
                    if (!eg_trait_vec_push_unique(&list, &count, &cap, te)) {
                        eg_cand_vec_free(&cands);
                        free(list);
                        return 0u;
                    }
                }
            }
        }
        eg_cand_vec_free(&cands);
    }

    /* 3. Anonymous `use ...::Trait as _;` imports */
    for (i = 0u; i < it->unnamed_count; ++i) {
        const EgItem *item = &impl->items[it->unnamed_traits[i]];
        if (item->kind == MB_SYM_TRAIT) {
            MbEgTraitEntry te;
            te.def_id = item->def_id;
            te.crate_id = item->crate_id;
            te.owner_mod = item->owner_mod;
            te.name = eg_str_get(&impl->intern, item->name_id);
            te.bound_name = eg_str_get(&impl->intern, impl->kw_underscore);
            te.c_symbol = eg_str_get(&impl->intern, item->c_symbol_id);
            if (!eg_trait_vec_push_unique(&list, &count, &cap, te)) {
                free(list);
                return 0u;
            }
        }
    }

    if (count > 1u) {
        qsort(list, count, sizeof(MbEgTraitEntry), eg_cmp_trait_entry);
    }
    if (out_entries != NULL && out_cap > 0u && count > 0u) {
        size_t to_copy = (count < out_cap) ? count : out_cap;
        memcpy(out_entries, list, to_copy * sizeof(MbEgTraitEntry));
    }
    free(list);
    return count;
}

static int eg_cmp_export_entry(const void *pa, const void *pb) {
    const MbEgExportEntry *a = (const MbEgExportEntry *)pa;
    const MbEgExportEntry *b = (const MbEgExportEntry *)pb;
    int c;
    if ((int)a->ns < (int)b->ns) {
        return -1;
    }
    if ((int)a->ns > (int)b->ns) {
        return 1;
    }
    c = strcmp(a->bound_name, b->bound_name);
    if (c != 0) {
        return c;
    }
    if (a->def_id < b->def_id) {
        return -1;
    }
    if (a->def_id > b->def_id) {
        return 1;
    }
    return 0;
}

static bool eg_export_vec_push(
    MbEgExportEntry **vec,
    size_t *count,
    size_t *cap,
    MbEgExportEntry entry
) {
    if (*count == *cap) {
        size_t next_cap = (*cap == 0u) ? 16u : (*cap * 2u);
        MbEgExportEntry *nb;
        if (next_cap < *cap || next_cap > SIZE_MAX / sizeof(MbEgExportEntry)) {
            return false;
        }
        nb = (MbEgExportEntry *)realloc(*vec, next_cap * sizeof(MbEgExportEntry));
        if (nb == NULL) {
            return false;
        }
        *vec = nb;
        *cap = next_cap;
    }
    (*vec)[*count] = entry;
    *count += 1u;
    return true;
}

size_t mb_eg_list_mod_exports(
    const MbExportGraph *g,
    MbModId target_mod,
    MbModId viewer_mod,
    uint8_t ns_mask,
    MbEgExportEntry *out_entries,
    size_t out_cap
) {
    const MbExportGraphImpl *impl;
    const EgDirectTable *dt;
    const EgImportTable *it;
    uint8_t eff_mask = (ns_mask == 0u) ? MB_NS_MASK_ALL : (uint8_t)(ns_mask & MB_NS_MASK_ALL);
    MbEgExportEntry *list = NULL;
    size_t count = 0u;
    size_t cap = 0u;
    size_t i;

    if (g == NULL || g->impl == NULL || eff_mask == 0u ||
        target_mod == MB_MOD_NONE || (size_t)target_mod >= g->impl->mod_count ||
        viewer_mod == MB_MOD_NONE || (size_t)viewer_mod >= g->impl->mod_count) {
        return 0u;
    }
    impl = g->impl;
    dt = &impl->direct_tables[target_mod];
    it = &impl->import_tables[target_mod];

    for (i = 0u; i < dt->count; ++i) {
        EgCandVec cands;
        MbEgResStatus st;
        uint8_t ns = dt->slots[i].ns;
        if ((eff_mask & (uint8_t)(1u << ns)) == 0u) {
            continue;
        }
        eg_cand_vec_init(&cands);
        st = eg_lookup_slot(impl, impl->import_tables, target_mod, dt->slots[i].name_id, ns, viewer_mod, &cands);
        if (st == MB_EG_RES_OK) {
            const EgItem *item = &impl->items[eg_cand_vec_data(&cands)[0].item_idx];
            MbEgExportEntry ee;
            ee.def_id = item->def_id;
            ee.crate_id = item->crate_id;
            ee.owner_mod = item->owner_mod;
            ee.target_mod = item->target_mod;
            ee.kind = item->kind;
            ee.ns = (MbNamespace)ns;
            ee.bound_name = eg_str_get(&impl->intern, dt->slots[i].name_id);
            ee.orig_name = eg_str_get(&impl->intern, item->name_id);
            ee.c_symbol = eg_str_get(&impl->intern, item->c_symbol_id);
            if (!eg_export_vec_push(&list, &count, &cap, ee)) {
                eg_cand_vec_free(&cands);
                free(list);
                return 0u;
            }
        }
        eg_cand_vec_free(&cands);
    }

    for (i = 0u; i < it->count; ++i) {
        EgCandVec cands;
        MbEgResStatus st;
        uint8_t ns = it->slots[i].ns;
        if ((eff_mask & (uint8_t)(1u << ns)) == 0u) {
            continue;
        }
        if (eg_direct_table_find(dt, it->slots[i].name_id, ns) != NULL) {
            continue;
        }
        eg_cand_vec_init(&cands);
        st = eg_lookup_slot(impl, impl->import_tables, target_mod, it->slots[i].name_id, ns, viewer_mod, &cands);
        if (st == MB_EG_RES_OK) {
            const EgItem *item = &impl->items[eg_cand_vec_data(&cands)[0].item_idx];
            MbEgExportEntry ee;
            ee.def_id = item->def_id;
            ee.crate_id = item->crate_id;
            ee.owner_mod = item->owner_mod;
            ee.target_mod = item->target_mod;
            ee.kind = item->kind;
            ee.ns = (MbNamespace)ns;
            ee.bound_name = eg_str_get(&impl->intern, it->slots[i].name_id);
            ee.orig_name = eg_str_get(&impl->intern, item->name_id);
            ee.c_symbol = eg_str_get(&impl->intern, item->c_symbol_id);
            if (!eg_export_vec_push(&list, &count, &cap, ee)) {
                eg_cand_vec_free(&cands);
                free(list);
                return 0u;
            }
        }
        eg_cand_vec_free(&cands);
    }

    if (count > 1u) {
        qsort(list, count, sizeof(MbEgExportEntry), eg_cmp_export_entry);
    }
    if (out_entries != NULL && out_cap > 0u && count > 0u) {
        size_t to_copy = (count < out_cap) ? count : out_cap;
        memcpy(out_entries, list, to_copy * sizeof(MbEgExportEntry));
    }
    free(list);
    return count;
}

/* =========================================================================
 * Public Helpers
 * ========================================================================= */

bool mb_eg_is_visible(
    const MbExportGraph *g,
    MbModId owner_mod,
    MbVis vis,
    MbModId viewer_mod
) {
    EgVisScope vs;
    if (g == NULL || g->impl == NULL ||
        owner_mod == MB_MOD_NONE || (size_t)owner_mod >= g->impl->mod_count ||
        viewer_mod == MB_MOD_NONE || (size_t)viewer_mod >= g->impl->mod_count) {
        return false;
    }
    vs = eg_make_vis_scope(g->impl, owner_mod, vis);
    return eg_vis_allows(g->impl, vs, viewer_mod);
}

const char *mb_eg_res_status_str(MbEgResStatus status) {
    switch (status) {
        case MB_EG_RES_OK:           return "ok";
        case MB_EG_RES_NOT_FOUND:    return "not_found";
        case MB_EG_RES_PRIVATE:      return "private";
        case MB_EG_RES_AMBIGUOUS:    return "ambiguous";
        case MB_EG_RES_INVALID_PATH: return "invalid_path";
    }
    return "unknown";
}

const char *mb_eg_sym_kind_str(MbSymKind kind) {
    switch (kind) {
        case MB_SYM_STRUCT:     return "struct";
        case MB_SYM_ENUM:       return "enum";
        case MB_SYM_UNION:      return "union";
        case MB_SYM_TYPE_ALIAS: return "type_alias";
        case MB_SYM_TRAIT:      return "trait";
        case MB_SYM_FN:         return "fn";
        case MB_SYM_CONST:      return "const";
        case MB_SYM_STATIC:     return "static";
        case MB_SYM_MOD:        return "mod";
        case MB_SYM_MACRO:      return "macro";
        case MB_SYM_REEXPORT:   return "reexport";
        case MB_SYM_VARIANT:    return "variant";
    }
    return "unknown";
}
