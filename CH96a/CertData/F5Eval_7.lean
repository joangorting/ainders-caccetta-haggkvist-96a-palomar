/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CH96a.CertData.F5CheckCore

@[expose] public section

namespace CH96a.CertData

set_option maxRecDepth 16384

theorem canon5_match_7 : checkCanon5Range 277 40 = true := rfl
theorem canon5_distinct_7 : checkCanon5DistinctPair 277 40 = true := rfl
theorem f5_tables_ok_277 : checkF5TablesRange 277 20 = true := rfl
theorem f5_tables_ok_297 : checkF5TablesRange 297 20 = true := rfl
theorem a5b5_match_277 : checkA5B5Range 277 10 = true := rfl
theorem a5b5_match_287 : checkA5B5Range 287 10 = true := rfl
theorem a5b5_match_297 : checkA5B5Range 297 10 = true := rfl
theorem a5b5_match_307 : checkA5B5Range 307 10 = true := rfl

end CH96a.CertData
