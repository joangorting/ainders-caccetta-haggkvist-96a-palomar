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

theorem canon5_match_0 : checkCanon5Range 0 39 = true := rfl
theorem canon5_distinct_0 : checkCanon5DistinctPair 0 39 = true := rfl
theorem f5_tables_ok_0 : checkF5TablesRange 0 20 = true := rfl
theorem f5_tables_ok_20 : checkF5TablesRange 20 19 = true := rfl
theorem a5b5_match_0 : checkA5B5Range 0 10 = true := rfl
theorem a5b5_match_10 : checkA5B5Range 10 10 = true := rfl
theorem a5b5_match_20 : checkA5B5Range 20 10 = true := rfl
theorem a5b5_match_30 : checkA5B5Range 30 9 = true := rfl

end CH96a.CertData
