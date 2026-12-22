/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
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
