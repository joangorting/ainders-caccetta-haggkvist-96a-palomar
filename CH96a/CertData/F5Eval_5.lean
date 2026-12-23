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

theorem canon5_match_5 : checkCanon5Range 198 39 = true := rfl
theorem canon5_distinct_5 : checkCanon5DistinctPair 198 39 = true := rfl
theorem f5_tables_ok_198 : checkF5TablesRange 198 20 = true := rfl
theorem f5_tables_ok_218 : checkF5TablesRange 218 19 = true := rfl
theorem a5b5_match_198 : checkA5B5Range 198 10 = true := rfl
theorem a5b5_match_208 : checkA5B5Range 208 10 = true := rfl
theorem a5b5_match_218 : checkA5B5Range 218 10 = true := rfl
theorem a5b5_match_228 : checkA5B5Range 228 9 = true := rfl

end CH96a.CertData
