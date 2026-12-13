import ImportedProofs.Secp256k1LiftX.RISCV64.StackWindow

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations execute)
open Crypto.RISCV64.Linked (Replay Images Loaded checkFragment)

def stackDelta (op : Op) : Option Addr :=
  if op.registerTarget ≠ some 2#5 then some 0
  else match op with
  | .core (.core (.core (.core (.scalar ⟨.addi dst src delta, _⟩)))) =>
    if dst = 2#5 ∧ src = 2#5 then some delta else none
  | _ => none

private theorem stack_delta_effect (op : Op) (s : CPU) {delta : Addr}
    (checked : stackDelta op = some delta) : (op.step s).reg 2 = s.reg 2 + delta := by
  unfold stackDelta at checked
  split at checked
  · rename_i keeps
    rw [op.keeps_register s 2 keeps, ← Option.some.inj checked]
    exact (BitVec.add_zero _).symm
  · split at checked
    · rename_i dst src imm width bad
      split at checked
      · rename_i valid
        obtain ⟨rfl, rfl⟩ := valid
        have e := Option.some.inj checked
        subst delta
        change ((s.advance width).put 2 (s.reg 2 + imm)).reg 2 = _
        simp [Crypto.RISCV64.reg_put]
      · contradiction
    · contradiction

def validDepth (d : Addr) : Bool := decide (d.toNat ≤ 512 ∧ d.toNat % 16 = 0)

def scanStack : List Op → Addr → Option Addr
  | [], depth => if validDepth depth then some depth else none
  | op :: tail, depth =>
    if validDepth depth then (stackDelta op).bind (fun delta => scanStack tail (depth - delta)) else none

def StackEndpoint (origin : Addr) (s : CPU) : Prop :=
  ∃ depth : Addr, validDepth depth = true ∧ s.reg 2 = origin - depth

inductive StackReplay {Label : Type} (code : Images Label) (origin : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil {s} (bound : StackEndpoint origin s) : StackReplay code origin s [] s
  | step {s t r op events} (bound : StackEndpoint origin s) (decoded : code.fetch r s = some op)
      (tail : StackReplay code origin (op.step s) events t) :
      StackReplay code origin s (op.accesses s :: events) t

theorem StackReplay.append {Label : Type} {code : Images Label} {origin : Addr} {s t u : CPU}
    {a b : List (List Access)} (front : StackReplay code origin s a t) (back : StackReplay code origin t b u) :
    StackReplay code origin s (a ++ b) u := by
  induction front with
  | nil _ => exact back
  | step bound decoded _ ih => exact .step bound decoded (ih back)

private theorem scan_head {op : Op} {rest : List Op} {i j : Addr}
    (safe : scanStack (op :: rest) i = some j) :
    validDepth i = true ∧ ∃ delta, stackDelta op = some delta ∧ scanStack rest (i - delta) = some j := by
  unfold scanStack at safe
  split at safe
  · exact ⟨‹_›, Option.bind_eq_some_iff.mp safe⟩
  · contradiction

theorem stack_fragment {Label : Type} {images : Images Label} {r : Label} {s t : CPU}
    {origin depth endDepth : Addr} {off : Nat} {ops : List Op}
    (checked : checkFragment images r off ops = true)
    (atStart : s.pc = images.address r + BitVec.ofNat 64 off)
    (code : Loaded images s.mem)
    (safe : scanStack ops depth = some endDepth)
    (stack : s.reg 2 = origin - depth)
    (replay : Replay images s (observations ops s) t)
    (unique : ∀ {x : CPU} {a b : Label} {i j : Op},
      images.fetch a x = some i → images.fetch b x = some j → i = j) :
    StackReplay images origin s (observations ops s) t ∧ t.reg 2 = origin - endDepth ∧ t = execute ops s := by
  induction ops generalizing s t off depth with
  | nil =>
    cases replay
    unfold scanStack at safe
    split at safe
    · cases Option.some.inj safe
      exact ⟨.nil ⟨_, ‹_›, stack⟩, stack, rfl⟩
    · contradiction
  | cons op rest ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, _, _, fit⟩, linear⟩, tailCheck⟩ := checked
    obtain ⟨depthSafe, delta, changeSp, safeTail⟩ := scan_head safe
    have fetched := Images.fetch_loaded code atStart fit parsed
    have nextSP : (op.step s).reg 2 = origin - (depth - delta) := by
      rw [stack_delta_effect op s changeSp, stack]
      bv_omega
    change Replay images s (op.accesses s :: observations rest (op.step s)) t at replay
    generalize obs : observations rest (op.step s) = seen at replay
    generalize access : op.accesses s = head at replay
    cases replay with
    | @step _ _ label real _ got grants walked =>
      have same := unique fetched got
      subst real
      have tailPath : Replay images (op.step s) (observations rest (op.step s)) t := obs ▸ walked
      cases rest with
      | nil =>
        cases tailPath
        unfold scanStack at safeTail
        split at safeTail
        · cases Option.some.inj safeTail
          exact ⟨.step ⟨depth, depthSafe, stack⟩ fetched (.nil ⟨_, ‹_›, nextSP⟩), nextSP, rfl⟩
        · contradiction
      | cons next more =>
        have moved := op.linear_pc (by simpa using linear) s
        rw [atStart, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
        obtain ⟨stays, final, exactCPU⟩ := ih tailCheck moved (code.after_step grants) safeTail nextSP tailPath
        exact ⟨.step ⟨depth, depthSafe, stack⟩ fetched stays, final, exactCPU⟩

theorem split_replay {Label : Type} {code : Images Label} {s t : CPU} {a b : List (List Access)}
    (walk : Replay code s (a ++ b) t) :
    ∃ mid, Replay code s a mid ∧ Replay code mid b t := by
  induction a generalizing s with
  | nil => exact ⟨s, .nil _, walk⟩
  | cons head tail ih =>
    change Replay code s (head :: (tail ++ b)) t at walk
    cases walk with
    | step fetched access later =>
      obtain ⟨mid, first, rest⟩ := ih later
      exact ⟨mid, .step fetched access first, rest⟩

theorem stack_fragment_prefix {Label : Type} {images : Images Label} {r : Label} {s t : CPU}
    {origin depth endDepth : Addr} {off : Nat} {ops : List Op} {suffix : List (List Access)}
    (checked : checkFragment images r off ops = true)
    (atStart : s.pc = images.address r + BitVec.ofNat 64 off)
    (code : Loaded images s.mem)
    (safe : scanStack ops depth = some endDepth)
    (stack : s.reg 2 = origin - depth)
    (replay : Replay images s (observations ops s ++ suffix) t)
    (unique : ∀ {x : CPU} {a b : Label} {i j : Op},
      images.fetch a x = some i → images.fetch b x = some j → i = j) :
    StackReplay images origin s (observations ops s) (execute ops s) ∧
      (execute ops s).reg 2 = origin - endDepth ∧
      Replay images (execute ops s) suffix t ∧ Loaded images (execute ops s).mem := by
  obtain ⟨_, front, back⟩ := split_replay replay
  obtain ⟨walk, endpoint, rfl⟩ := stack_fragment checked atStart code safe stack front unique
  exact ⟨walk, endpoint, back, front.keeps_code code⟩

theorem StackEndpoint.numeric {origin : Addr} {s : CPU} (held : StackEndpoint origin s)
    (available : 512 ≤ origin.toNat) (aligned : origin.toNat % 16 = 0) :
    origin.toNat - 512 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat ≤ origin.toNat ∧
      (s.reg 2).toNat % 16 = 0 := by
  obtain ⟨depth, checked, pos⟩ := held
  have limits : depth.toNat ≤ 512 ∧ depth.toNat % 16 = 0 := of_decide_eq_true checked
  rw [pos, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

theorem StackReplay.prefix_endpoint {initial start finish mid : CPU} (c : EntryResources initial)
    (stop : ¬ (imageAt initial).Contains (initial.reg 1))
    {events seen : List (List Access)}
    (complete : StackReplay (images initial.pc) (initial.reg 2) start events finish)
    (ret : finish.pc = initial.reg 1)
    (observed : Replay (images initial.pc) start seen mid) : StackEndpoint (initial.reg 2) mid := by
  induction complete generalizing mid seen with
  | nil bound =>
    cases observed with
    | nil => exact bound
    | @step _ _ routine op _ fetched _ _ =>
      exact (stop (ret ▸ c.fetch_inside routine _ (fetch_inside (c.fetch_valid routine) fetched))).elim
  | step bound fetched _ ih =>
    cases observed with
    | nil => exact bound
    | step parsed _ suffix =>
      have same := unique_instruction c fetched parsed
      cases same
      exact ih ret suffix


theorem same_endpoint {Label : Type} {code : Images Label} {s a b : CPU}
    {events : List (List Access)} (left : Replay code s events a) (right : Replay code s events b)
    (unique : ∀ {x : CPU} {i j : Label} {f g : Op},
      code.fetch i x = some f → code.fetch j x = some g → f = g) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | @step x _ _ op rest decoded granted suffix ih =>
    generalize eq : op.accesses x = group at right
    cases right with
    | step fetched permitted later =>
      cases unique decoded fetched
      exact ih later

theorem stack_suffix {s t u : CPU} (c : EntryResources s) {first last : List (List Access)}
    (known : Replay (images s.pc) s first t) (ran : Replay (images s.pc) s (first ++ last) u) :
    Replay (images s.pc) t last u := by
  obtain ⟨_, earlier, later⟩ := split_replay ran
  exact (same_endpoint earlier known (unique_instruction c)) ▸ later

theorem StackReplay.same_end {s start a b : CPU} {events : List (List Access)} (c : EntryResources s)
    (left : StackReplay (images s.pc) (s.reg 2) start events a)
    (right : Replay (images s.pc) start events b) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | @step x _ _ op rest _ decoded _ ih =>
    generalize eq : op.accesses x = group at right
    cases right with
    | step fetched _ later =>
      cases unique_instruction c decoded fetched
      exact ih later

open Discv5.Imported.Secp256k1PointAffine.RISCV64 (OctetAgreement)

theorem StackReplay.transfer {Label Source : Type} {images : Images Label} {foreign : Images Source}
    {origin : Addr} {s t a b : CPU} {events : List (List Access)}
    (safety : StackReplay foreign origin s events t)
    (route : ∀ {r x op}, foreign.fetch r x = some op → ∃ label, images.fetch label x = some op)
    (similar : OctetAgreement s a) (actual : Replay images a events b)
    (unique : ∀ {x : CPU} {i j : Label} {f g : Op},
      images.fetch i x = some f → images.fetch j x = some g → f = g) :
    StackReplay images origin a events b := by
  induction safety generalizing a b with
  | nil safe =>
    cases actual
    obtain ⟨depth, valid, shape⟩ := safe
    exact .nil ⟨depth, valid, (congrArg (fun regs => (CPU.mk 0 regs a.mem).reg 2) similar.registers).symm.trans shape⟩
  | @step s t r op events safe parsed suffix ih =>
    obtain ⟨depth, valid, shape⟩ := safe
    have bound : StackEndpoint origin a := ⟨depth, valid,
      (congrArg (fun regs => (CPU.mk 0 regs a.mem).reg 2) similar.registers).symm.trans shape⟩
    have observations := similar.accesses op
    rw [observations] at actual
    generalize eq : op.accesses a = access at actual
    cases actual with
    | @step _ _ label native _ fetched _ later =>
      obtain ⟨mapped, decode⟩ := route parsed
      have expected := (OctetAgreement.fetch (images := images) similar mapped).symm.trans decode
      have same := unique expected fetched
      subst native
      have sound := ih (similar.step op) later
      have completed : StackReplay images origin a (op.accesses a :: events) b := .step bound expected sound
      simpa only [observations] using (show StackReplay images origin a (op.accesses s :: events) b from
        congrArg (· :: events) observations ▸ completed)


end Discv5.Imported.Secp256k1LiftX.RISCV64
