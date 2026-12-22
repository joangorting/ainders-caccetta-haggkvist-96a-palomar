/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CH96a.CertData.F5CheckCore

@[expose] public section

namespace CH96a.CertData

set_option maxRecDepth 16384

theorem canon5_match_2 : checkCanon5Range 79 39 = true := rfl
theorem canon5_distinct_2 : checkCanon5DistinctPair 79 39 = true := rfl
theorem f5_tables_ok_79 : checkF5TablesRange 79 20 = true := rfl
theorem f5_tables_ok_99 : checkF5TablesRange 99 19 = true := rfl
theorem a5b5_match_79 : checkA5B5Range 79 10 = true := rfl
theorem a5b5_match_89 : checkA5B5Range 89 10 = true := rfl
theorem a5b5_match_99 : checkA5B5Range 99 10 = true := rfl
theorem a5b5_match_109 : checkA5B5Range 109 9 = true := rfl

end CH96a.CertData
