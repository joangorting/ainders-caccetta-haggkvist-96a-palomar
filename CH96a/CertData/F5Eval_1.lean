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

theorem canon5_match_1 : checkCanon5Range 39 40 = true := rfl
theorem canon5_distinct_1 : checkCanon5DistinctPair 39 40 = true := rfl
theorem f5_tables_ok_39 : checkF5TablesRange 39 20 = true := rfl
theorem f5_tables_ok_59 : checkF5TablesRange 59 20 = true := rfl
theorem a5b5_match_39 : checkA5B5Range 39 10 = true := rfl
theorem a5b5_match_49 : checkA5B5Range 49 10 = true := rfl
theorem a5b5_match_59 : checkA5B5Range 59 10 = true := rfl
theorem a5b5_match_69 : checkA5B5Range 69 10 = true := rfl

end CH96a.CertData
