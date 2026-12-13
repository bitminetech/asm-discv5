import ImportedProofs.Secp256k1PointMul.X86_64.Geometry

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte MemoryEffect ObservedByte ReadsAgree platformState)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X25519.Invert.X86_64 (LinkedForm linked_platform isVariableShift shiftByCL)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses localAccesses_overlay execute_live_before operationChecked operation_checked)

def negMask : Instr := ⟨.un .neg .q (.reg .rax), 3⟩
def decrement : Instr := ⟨.un .dec .q (.reg .r12), 3⟩

inductive WrapperForm (i : Instr) : Prop
  | ordinary (form : LinkedForm i)
  | negate (eq : i = negMask)

def wrapperAccesses (s : Cpu) (i : Instr) :=
  if i = negMask then some [] else localAccesses s i

private theorem wrapper_overlay (s : Cpu) (m : Mem) (i : Instr) :
    wrapperAccesses {s with mem := m} i = wrapperAccesses s i := by
  simp only [wrapperAccesses, localAccesses_overlay]

set_option linter.unusedSimpArgs false in
private theorem negate_memory (s : Cpu) (m : Mem) (live : s.ms = none) :
    (step negMask s).mem = s.mem ∧ step negMask {s with mem := m} = {step negMask s with mem := m} := by
  simp [negMask, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags]

set_option linter.unusedSimpArgs false in
private theorem negate_platform (s : Cpu) (live : s.ms = none) :
    platformState (step negMask s) = platformState s := by
  simp [negMask, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.neg, Flags.sub, Flags.fromResult, platformState]

private theorem wrapper_memory {i : Instr} (form : WrapperForm i) (s : Cpu) (m : Mem)
    (data : List Crypto.ARM64.Imported.DataAccess) (live : s.ms = none)
    (seen : wrapperAccesses s i = some data) (agree : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  by_cases h : i = negMask
  · subst i
    obtain ⟨memory, overlay⟩ := negate_memory s m live
    exact ⟨.none, fun _ h => h.elim, memory, overlay⟩
  · cases form with
    | negate eq => contradiction
    | ordinary f => exact f.memory_effect s m data live (by simpa only [wrapperAccesses, if_neg h] using seen) agree

def familyAt (base : Val) : Family Image where
  bytes := imageBytes
  address := imageAddress base
  decoder
    | .wrapper => decodeChunk
    | .add i => (Secp256k1PointAdd.X86_64.familyAt (addBase base)).decoder i
    | .double i => (Secp256k1PointDouble.X86_64.familyAt (doubleBase base)).decoder i
  form
    | .wrapper => WrapperForm
    | .add i => (Secp256k1PointAdd.X86_64.familyAt (addBase base)).form i
    | .double i => (Secp256k1PointDouble.X86_64.familyAt (doubleBase base)).form i
  observes
    | .wrapper => wrapperAccesses
    | .add i => (Secp256k1PointAdd.X86_64.familyAt (addBase base)).observes i
    | .double i => (Secp256k1PointDouble.X86_64.familyAt (doubleBase base)).observes i
  observes_overlay := by
    intro i s m op
    cases i with
    | wrapper => exact wrapper_overlay s m op
    | add i => exact (Secp256k1PointAdd.X86_64.familyAt (addBase base)).observes_overlay i s m op
    | double i => exact (Secp256k1PointDouble.X86_64.familyAt (doubleBase base)).observes_overlay i s m op
  memory_effect := by
    intro i op kind s m data live seen same
    cases i with
    | wrapper => exact wrapper_memory kind s m data live seen same
    | add i => exact (Secp256k1PointAdd.X86_64.familyAt (addBase base)).memory_effect kind s m data live seen same
    | double i => exact (Secp256k1PointDouble.X86_64.familyAt (doubleBase base)).memory_effect kind s m data live seen same
  platform := by
    intro i op kind s live
    cases i with
    | wrapper =>
      change WrapperForm op at kind
      cases kind with
      | ordinary f => exact linked_platform f s live
      | negate eq => exact eq ▸ negate_platform s live
    | add i => exact (Secp256k1PointAdd.X86_64.familyAt (addBase base)).platform kind s live
    | double i => exact (Secp256k1PointDouble.X86_64.familyAt (doubleBase base)).platform kind s live

theorem embed_add {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (Secp256k1PointAdd.X86_64.familyAt (addBase base)) a s events t) :
    LinkedReplay (familyAt base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t i op events data live fetch form obs grant _ ih =>
    exact LinkedReplay.step (family := familyAt base) (r := Image.add i) live fetch form obs grant ih

theorem embed_double {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (run : LinkedReplay (Secp256k1PointDouble.X86_64.familyAt (doubleBase base)) a s events t) :
    LinkedReplay (familyAt base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t i op events data live fetch form obs grant _ ih =>
    exact LinkedReplay.step (family := familyAt base) (r := Image.double i) live fetch form obs grant ih

def checkForm (i : Instr) : Bool :=
  decide (i = negMask) || decide (i = decrement) || isVariableShift i || operationChecked i.op

private theorem checked_form {i : Instr} (known : checkForm i = true) : WrapperForm i := by
  simp only [checkForm, Bool.or_eq_true, decide_eq_true_eq] at known
  rcases known with ((neg | dec) | shift) | ordinary
  · exact .negate neg
  · subst i
    exact .ordinary (.localInstruction (.scalar ⟨Crypto.X86_64.ScalarForm.count false .q (.reg .r12), rfl⟩))
  · have eq : i = shiftByCL := by
      unfold isVariableShift at shift
      split at shift
      · rfl
      · contradiction
    exact .ordinary (.variableShift eq)
  · exact .ordinary (.localInstruction (operation_checked ordinary))

def linear (i : Instr) : Bool := decide (i = negMask) || Crypto.P256.ModPow.X86_64.linear i

private theorem next_pc {i : Instr} {s : Cpu} (form : checkForm i = true)
    (live : s.ms = none) (next : (step i s).ms = none) (seq : linear i = true) :
    (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
  by_cases neg : i = negMask
  · subst i
    simp [negMask, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags]
  · simp only [linear, neg, decide_false, Bool.false_or] at seq
    by_cases dec : i = decrement
    · subst i
      have known : Crypto.Poly1305.X86_64.LocalForm decrement :=
        .scalar ⟨Crypto.X86_64.ScalarForm.count false .q (.reg .r12), rfl⟩
      exact known.next_pc live next (by decide)
    · apply Crypto.P256.ModPow.X86_64.next_pc _ live next seq
      have basic : (isVariableShift i || operationChecked i.op) = true := by
        simpa only [checkForm, neg, dec, decide_false, Bool.false_or] using form
      simp only [Crypto.P256.ModPow.X86_64.checkForm, Bool.or_eq_true]
      rcases Bool.or_eq_true_iff.mp basic with shift | ordinary
      · exact Or.inl (Or.inr shift)
      · exact Or.inr ordinary

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail => decide (decodeAt off = some i ∧ off + i.len ≤ 502 ∧ off < 2 ^ 64) &&
      checkForm i && (tail.isEmpty || linear i) && checkFragment (off + i.len) tail

def WrapperGrants (a : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: tail, s =>
    (∃ data, wrapperAccesses s i = some data ∧
      ∀ access ∈ data, ∀ p, DataByte access p → canonical p = true ∧
        (if access.write then a.writable p else a.readable p)) ∧ WrapperGrants a tail (step i s)

def wrapperEvents : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (wrapperAccesses s i).getD []) :: wrapperEvents tail (step i s)

theorem grants_append {a : Authority} {s : Cpu} {xs ys : List Instr} :
    WrapperGrants a (xs ++ ys) s ↔ WrapperGrants a xs s ∧ WrapperGrants a ys (execute xs s) := by
  induction xs generalizing s with
  | nil => simp [WrapperGrants, execute]
  | cons i tail ih =>
    simp only [List.cons_append, WrapperGrants, execute, List.foldl_cons, ih, and_assoc]

theorem scalar_grants {a : Authority} {s : Cpu} {ops : List Instr}
    (ordinary : negMask ∉ ops) (grant : DataGrants a ops s) :
    WrapperGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i tail ih =>
    have first : i ≠ negMask := fun eq => ordinary (eq ▸ List.mem_cons_self)
    have later : negMask ∉ tail := fun member => ordinary (List.mem_cons_of_mem _ member)
    obtain ⟨⟨data, seen, permissions⟩, tailGrants⟩ := grant
    exact ⟨⟨data, by simpa only [wrapperAccesses, if_neg first] using seen, permissions⟩,
      ih later tailGrants⟩

theorem wrapperEvents_length (ops : List Instr) (s : Cpu) :
    (wrapperEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [wrapperEvents, List.length_cons, ih]

theorem events_append (xs ys : List Instr) (s : Cpu) :
    wrapperEvents (xs ++ ys) s = wrapperEvents xs s ++ wrapperEvents ys (execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, wrapperEvents, execute, List.foldl_cons, ih]


theorem image_extent : byteLength instructions = 502 := by decide +kernel

private theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority instructions base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ 502) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by rw [image_extent]; omega)

theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (data : WrapperGrants a ops s) (live : (execute ops s).ms = none) :
    LinkedReplay (familyAt base) a s (wrapperEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, form⟩, linearity⟩, rest⟩ := checked
    obtain ⟨⟨events, observed, grant⟩, later⟩ := data
    have prior := execute_live_before (i :: tail) s live
    have fetched := fetch_loaded code pc bound decoded
    have attach {t : Cpu} {ev : List Event} (remaining : LinkedReplay (familyAt base) a (step i s) ev t) :
        LinkedReplay (familyAt base) a s ((s.rip, i, events) :: ev) t :=
      LinkedReplay.step (family := familyAt base) (r := Image.wrapper) prior fetched (checked_form form) observed ⟨fetch_rights rights pc fits, grant⟩ remaining
    change LinkedReplay (familyAt base) a s
      ((s.rip, i, (wrapperAccesses s i).getD []) :: wrapperEvents tail (step i s)) (execute tail (step i s))
    rw [observed]
    cases tail with
    | nil => exact attach (.nil _)
    | cons next more =>
      have nextLive := execute_live_before (next :: more) (step i s) live
      have linear : linear i = true := by simpa using linearity
      have moved : (step i s).rip = base + BitVec.ofNat 64 (off + i.len) := by
        rw [next_pc form prior nextLive linear, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have first := attach (.nil (step i s))
      exact attach (ih rest moved (first.keeps_code rights code) later live)

theorem events_ordinary (ops : List Instr) (s : Cpu) (ordinary : negMask ∉ ops) :
    wrapperEvents ops s = Crypto.X25519.Mul.X86_64.publicEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    have notHead : op ≠ negMask := fun eq => ordinary (eq ▸ List.mem_cons_self)
    have notTail : negMask ∉ tail := fun member => ordinary (List.mem_cons_of_mem _ member)
    simp only [wrapperEvents, Crypto.X25519.Mul.X86_64.publicEvents, wrapperAccesses,
      if_neg notHead, ih _ notTail]

theorem no_neg_from_check {ops : List Instr}
    (checked : ops.all (fun op => decide (op ≠ negMask)) = true) : negMask ∉ ops := by
  intro hit
  have impossible := List.all_eq_true.mp checked _ hit
  simp at impossible

theorem fragment_public {s t : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true) (pc : s.rip = t.rip)
    (left : (execute ops s).ms = none) (right : (execute ops t).ms = none)
    (compared : ∀ i : Fin ops.length, wrapperAccesses (execute (ops.take i.val) s) ops[i.val] =
      wrapperAccesses (execute (ops.take i.val) t) ops[i.val]) :
    wrapperEvents ops s = wrapperEvents ops t := by
  induction ops generalizing s t off with
  | nil => rfl
  | cons op tail ih =>
    have same := compared ⟨0, by simp⟩
    change wrapperAccesses s op = wrapperAccesses t op at same
    simp only [wrapperEvents, pc, same, List.cons.injEq, true_and]
    cases tail with
    | nil => rfl
    | cons next rest =>
      simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨⟨⟨_, form⟩, seq⟩, decoded⟩ := checked
      have linearity : linear op = true := by simpa using seq
      have leftPC := next_pc form (execute_live_before (op :: next :: rest) s left)
        (execute_live_before (next :: rest) (step op s) left) linearity
      have rightPC := next_pc form (execute_live_before (op :: next :: rest) t right)
        (execute_live_before (next :: rest) (step op t) right) linearity
      have restChecked : checkFragment (off + op.len) (next :: rest) = true := by
        simpa only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] using decoded
      apply ih restChecked (leftPC.trans (congrArg (· + BitVec.ofNat 64 op.len) pc |>.trans rightPC.symm))
        left right
      intro i
      exact compared ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem call_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {disp : Val}
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (live : s.ms = none) (bound : off < 2 ^ 64) (fits : off + 5 ≤ 502)
    (decoded : decodeAt off = some ⟨.call (.rel disp), 5⟩)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (familyAt base) a s
      [(s.rip, ⟨.call (.rel disp), 5⟩, [⟨true, s.regs.get .rsp - 8#64, 8⟩])]
      (step ⟨.call (.rel disp), 5⟩ s) := by
  have fetched := fetch_loaded code pc bound decoded
  refine LinkedReplay.step (family := familyAt base) (r := Image.wrapper) live fetched (WrapperForm.ordinary (.directCall disp rfl)) rfl
    ⟨fetch_rights rights pc fits, ?_⟩ (.nil _)
  intro access occurs p hit
  obtain rfl := List.mem_singleton.mp occurs
  exact slot p hit

end Discv5.Imported.Secp256k1PointMul.X86_64
