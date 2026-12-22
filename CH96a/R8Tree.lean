/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Init

@[expose] public section

namespace CH96a

/-- Radix-8 literal lookup tree for fast kernel reduction (4 levels cover 4,096 entries;
5 levels cover 32,768 entries) using exclusively GMP-accelerated `Nat.mod` and `Nat.div`. -/
inductive R8Tree (α : Type) where
  | leaf (v : α) : R8Tree α
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : R8Tree α) : R8Tree α

namespace R8Tree

@[inline] def child {α : Type} (c0 c1 c2 c3 c4 c5 c6 c7 : R8Tree α) (r : Nat) : R8Tree α :=
  match r with
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3
  | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7

def get {α : Type} (default : α) : Nat → R8Tree α → Nat → α
  | _, .leaf v, _ => v
  | 0, .node _ _ _ _ _ _ _ _, _ => default
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    get default d (child c0 c1 c2 c3 c4 c5 c6 c7 (Nat.mod k 8)) (Nat.div k 8)

/-- Unrolled depth-2 getter (up to 64 entries). -/
def get2 {α : Type} (default : α) (t : R8Tree α) (k : Nat) : α :=
  match t with
  | .leaf v => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    match child c0 c1 c2 c3 c4 c5 c6 c7 (Nat.mod k 8) with
    | .leaf v => v
    | .node d0 d1 d2 d3 d4 d5 d6 d7 =>
      match child d0 d1 d2 d3 d4 d5 d6 d7 (Nat.mod (Nat.div k 8) 8) with
      | .leaf v => v
      | _ => default

/-- Unrolled depth-3 getter (up to 512 entries). -/
def get3 {α : Type} (default : α) (t : R8Tree α) (k : Nat) : α :=
  match t with
  | .leaf v => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    let k1 := Nat.div k 8
    match child c0 c1 c2 c3 c4 c5 c6 c7 (Nat.mod k 8) with
    | .leaf v => v
    | .node d0 d1 d2 d3 d4 d5 d6 d7 =>
      let k2 := Nat.div k1 8
      match child d0 d1 d2 d3 d4 d5 d6 d7 (Nat.mod k1 8) with
      | .leaf v => v
      | .node e0 e1 e2 e3 e4 e5 e6 e7 =>
        match child e0 e1 e2 e3 e4 e5 e6 e7 (Nat.mod k2 8) with
        | .leaf v => v
        | _ => default

/-- Unrolled depth-4 getter (up to 4,096 entries). -/
def get4 {α : Type} (default : α) (t : R8Tree α) (k : Nat) : α :=
  match t with
  | .leaf v => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    let k1 := Nat.div k 8
    match child c0 c1 c2 c3 c4 c5 c6 c7 (Nat.mod k 8) with
    | .leaf v => v
    | .node d0 d1 d2 d3 d4 d5 d6 d7 =>
      let k2 := Nat.div k1 8
      match child d0 d1 d2 d3 d4 d5 d6 d7 (Nat.mod k1 8) with
      | .leaf v => v
      | .node e0 e1 e2 e3 e4 e5 e6 e7 =>
        let k3 := Nat.div k2 8
        match child e0 e1 e2 e3 e4 e5 e6 e7 (Nat.mod k2 8) with
        | .leaf v => v
        | .node f0 f1 f2 f3 f4 f5 f6 f7 =>
          match child f0 f1 f2 f3 f4 f5 f6 f7 (Nat.mod k3 8) with
          | .leaf v => v
          | _ => default

/-- Unrolled depth-5 getter (up to 32,768 entries). -/
def get5 {α : Type} (default : α) (t : R8Tree α) (k : Nat) : α :=
  match t with
  | .leaf v => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    let k1 := Nat.div k 8
    match child c0 c1 c2 c3 c4 c5 c6 c7 (Nat.mod k 8) with
    | .leaf v => v
    | .node d0 d1 d2 d3 d4 d5 d6 d7 =>
      let k2 := Nat.div k1 8
      match child d0 d1 d2 d3 d4 d5 d6 d7 (Nat.mod k1 8) with
      | .leaf v => v
      | .node e0 e1 e2 e3 e4 e5 e6 e7 =>
        let k3 := Nat.div k2 8
        match child e0 e1 e2 e3 e4 e5 e6 e7 (Nat.mod k2 8) with
        | .leaf v => v
        | .node f0 f1 f2 f3 f4 f5 f6 f7 =>
          let k4 := Nat.div k3 8
          match child f0 f1 f2 f3 f4 f5 f6 f7 (Nat.mod k3 8) with
          | .leaf v => v
          | .node g0 g1 g2 g3 g4 g5 g6 g7 =>
            match child g0 g1 g2 g3 g4 g5 g6 g7 (Nat.mod k4 8) with
            | .leaf v => v
            | _ => default

def allOk {α : Type} (p : α → Bool) : R8Tree α → Bool
  | .leaf v => p v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    allOk p c0 && allOk p c1 && allOk p c2 && allOk p c3 &&
    allOk p c4 && allOk p c5 && allOk p c6 && allOk p c7

private theorem child_allOk {α : Type} {p : α → Bool}
    {c0 c1 c2 c3 c4 c5 c6 c7 : R8Tree α}
    (h0 : allOk p c0 = true) (h1 : allOk p c1 = true)
    (h2 : allOk p c2 = true) (h3 : allOk p c3 = true)
    (h4 : allOk p c4 = true) (h5 : allOk p c5 = true)
    (h6 : allOk p c6 = true) (h7 : allOk p c7 = true) (r : Nat) :
    allOk p (child c0 c1 c2 c3 c4 c5 c6 c7 r) = true := by
  unfold child
  match r with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | _ + 7 => exact h7

theorem get_ok {α : Type} {p : α → Bool} {default : α} (hd : p default = true)
    {t : R8Tree α} (h : allOk p t = true) (depth k : Nat) :
    p (get default depth t k) = true := by
  induction depth generalizing t k with
  | zero =>
    cases t with
    | leaf v => exact h
    | node _ _ _ _ _ _ _ _ => exact hd
  | succ d ih =>
    cases t with
    | leaf v => exact h
    | node c0 c1 c2 c3 c4 c5 c6 c7 =>
      simp only [allOk, Bool.and_eq_true] at h
      exact ih (child_allOk h.1.1.1.1.1.1.1 h.1.1.1.1.1.1.2 h.1.1.1.1.1.2
        h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2 _) _


theorem get2_eq_get {α : Type} (d : α) (t : R8Tree α) (k : Nat) : get2 d t k = get d 2 t k := by
  cases t with
  | leaf v => rfl
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    simp only [get2, get]
    cases child c0 c1 c2 c3 c4 c5 c6 c7 (Nat.mod k 8) with
    | leaf v => rfl
    | node d0 d1 d2 d3 d4 d5 d6 d7 =>
      simp only [get]
      cases child d0 d1 d2 d3 d4 d5 d6 d7 (Nat.mod (Nat.div k 8) 8) <;> rfl

theorem get3_eq_get {α : Type} (d : α) (t : R8Tree α) (k : Nat) : get3 d t k = get d 3 t k := by
  cases t with
  | leaf v => rfl
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    simp only [get3, get]
    cases child c0 c1 c2 c3 c4 c5 c6 c7 (Nat.mod k 8) with
    | leaf v => rfl
    | node d0 d1 d2 d3 d4 d5 d6 d7 =>
      simp only [get]
      cases child d0 d1 d2 d3 d4 d5 d6 d7 (Nat.mod (Nat.div k 8) 8) with
      | leaf v => rfl
      | node e0 e1 e2 e3 e4 e5 e6 e7 =>
        simp only [get]
        cases child e0 e1 e2 e3 e4 e5 e6 e7 (Nat.mod (Nat.div (Nat.div k 8) 8) 8) <;> rfl

theorem get4_eq_get {α : Type} (d : α) (t : R8Tree α) (k : Nat) : get4 d t k = get d 4 t k := by
  cases t with
  | leaf v => rfl
  | node c0 c1 c2 c3 c4 c5 c6 c7 =>
    simp only [get4, get]
    cases child c0 c1 c2 c3 c4 c5 c6 c7 (Nat.mod k 8) with
    | leaf v => rfl
    | node d0 d1 d2 d3 d4 d5 d6 d7 =>
      simp only [get]
      cases child d0 d1 d2 d3 d4 d5 d6 d7 (Nat.mod (Nat.div k 8) 8) with
      | leaf v => rfl
      | node e0 e1 e2 e3 e4 e5 e6 e7 =>
        simp only [get]
        cases child e0 e1 e2 e3 e4 e5 e6 e7 (Nat.mod (Nat.div (Nat.div k 8) 8) 8) with
        | leaf v => rfl
        | node f0 f1 f2 f3 f4 f5 f6 f7 =>
          simp only [get]
          cases child f0 f1 f2 f3 f4 f5 f6 f7 (Nat.mod (Nat.div (Nat.div (Nat.div k 8) 8) 8) 8) <;> rfl

theorem get2_ok {α : Type} {p : α → Bool} {d : α} (hd : p d = true) {t : R8Tree α}
    (h : allOk p t = true) (k : Nat) : p (get2 d t k) = true := by
  rw [get2_eq_get]; exact get_ok hd h 2 k

theorem get3_ok {α : Type} {p : α → Bool} {d : α} (hd : p d = true) {t : R8Tree α}
    (h : allOk p t = true) (k : Nat) : p (get3 d t k) = true := by
  rw [get3_eq_get]; exact get_ok hd h 3 k

theorem get4_ok {α : Type} {p : α → Bool} {d : α} (hd : p d = true) {t : R8Tree α}
    (h : allOk p t = true) (k : Nat) : p (get4 d t k) = true := by
  rw [get4_eq_get]; exact get_ok hd h 4 k

end R8Tree
end CH96a
