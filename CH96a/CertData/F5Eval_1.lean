/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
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
