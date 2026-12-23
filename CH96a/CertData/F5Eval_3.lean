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

theorem canon5_match_3 : checkCanon5Range 118 40 = true := rfl
theorem canon5_distinct_3 : checkCanon5DistinctPair 118 40 = true := rfl
theorem f5_tables_ok_118 : checkF5TablesRange 118 20 = true := rfl
theorem f5_tables_ok_138 : checkF5TablesRange 138 20 = true := rfl
theorem a5b5_match_118 : checkA5B5Range 118 10 = true := rfl
theorem a5b5_match_128 : checkA5B5Range 128 10 = true := rfl
theorem a5b5_match_138 : checkA5B5Range 138 10 = true := rfl
theorem a5b5_match_148 : checkA5B5Range 148 10 = true := rfl

end CH96a.CertData
