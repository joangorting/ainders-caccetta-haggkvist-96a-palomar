/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Original Lean 4 formalization code and newly synthesized certificate entries are
released under the MIT license (see LICENSE). Adapted order-6 basis graph indexing
and flag-algebra certificate structures/tables from Chucheng Xiang ([Xia2026b])
are subject to CC-BY-4.0 attribution terms (see THIRD_PARTY_NOTICES.md and ATTRIBUTION.md).
-/
module

public import CH96a.CertData.F5CheckCore

@[expose] public section

namespace CH96a.CertData

set_option maxRecDepth 16384

theorem canon5_match_6 : checkCanon5Range 237 40 = true := rfl
theorem canon5_distinct_6 : checkCanon5DistinctPair 237 40 = true := rfl
theorem f5_tables_ok_237 : checkF5TablesRange 237 20 = true := rfl
theorem f5_tables_ok_257 : checkF5TablesRange 257 20 = true := rfl
theorem a5b5_match_237 : checkA5B5Range 237 10 = true := rfl
theorem a5b5_match_247 : checkA5B5Range 247 10 = true := rfl
theorem a5b5_match_257 : checkA5B5Range 257 10 = true := rfl
theorem a5b5_match_267 : checkA5B5Range 267 10 = true := rfl

end CH96a.CertData
