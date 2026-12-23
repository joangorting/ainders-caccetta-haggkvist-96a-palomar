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

theorem canon5_match_4 : checkCanon5Range 158 40 = true := rfl
theorem canon5_distinct_4 : checkCanon5DistinctPair 158 40 = true := rfl
theorem f5_tables_ok_158 : checkF5TablesRange 158 20 = true := rfl
theorem f5_tables_ok_178 : checkF5TablesRange 178 20 = true := rfl
theorem a5b5_match_158 : checkA5B5Range 158 10 = true := rfl
theorem a5b5_match_168 : checkA5B5Range 168 10 = true := rfl
theorem a5b5_match_178 : checkA5B5Range 178 10 = true := rfl
theorem a5b5_match_188 : checkA5B5Range 188 10 = true := rfl

end CH96a.CertData
