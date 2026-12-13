import ImportedProofs.Secp256k1PointAdd.X86_64.Admission
import ImportedProofs.Secp256k1PointAdd.X86_64.Replay
import ImportedProofs.Secp256k1PointAdd.ARM64.Locals

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.P256.ModMul.X86_64 (CallGrants InputValues)
open Crypto.P256.ModAdd.X86_64 (Windows)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open ARM64 (SlotMap readMap applyMap)

inductive ChildWitness (base : Val) (authority : Authority) (s : Cpu) :
    Operation → List Event → Prop where
  | linear {op : Operation} {events : List Event} (small : op = .add ∨ op = .sub)
      (replay : Crypto.P256.ModAdd.X86_64.Replay (childInstructions op) (imageAddress base (.child op))
        authority s (childCode op) events (execute (childCode op) s)) :
      ChildWitness base authority s op events
  | product (pc : s.rip = imageAddress base (.child .mul)) (inputs : InputValues s) :
      ChildWitness base authority s .mul (Crypto.P256.ModMul.X86_64.observe (childCode .mul) s)

structure StageWitness {base : Val} (inv : Invocation base) (stage : Stage) (offset : Nat)
    (s : Cpu) (events : List Event) : Prop where
  state : BodyState inv s (base + BitVec.ofNat 64 (stageStart stage offset))
  called : Called stage base offset s (callee stage offset s)
  witnessed : ∃ child, events = callTrace stage offset s ++ child ∧
    ChildWitness base inv.authority (callee stage offset s) stage.operation child

def LocalView (entry : Cpu) (m : Mem) (map : SlotMap) : Prop :=
  ∀ slot v, map slot = some v →
    let value := ValueAt m (stackSlot entry slot).base
    value < prime ∧ montgomeryDecode value = v

theorem operand_value {base : Val} {inv : Invocation base} {s : Cpu} {pc : Val}
    (h : BodyState inv s pc) {map : SlotMap} (view : LocalView inv.cpu s.mem map)
    (op : Operand) {v : FieldElement} (read : readMap map op = some v) :
    let value := ValueAt s.mem (argument inv.cpu base op).base
    value < prime ∧ montgomeryDecode value = v := by
  cases op with
  | localSlot i => exact view i v read
  | b3 =>
    have kept := read_value_agree inv.b3Valid 0 (by decide : 0 + 32 ≤ 32)
      (fun p hp => h.readonly p (fun hs => inv.stackB3 p ⟨hs, hp⟩))
    have value : ValueAt s.mem (b3 base).base = 0x1500005025 :=
      (by simpa using kept : ValueAt s.mem (b3 base).base = ValueAt inv.cpu.mem (b3 base).base).trans inv.b3Value
    change some 21 = some v at read
    simp only [Option.some.injEq] at read
    simp only [argument, value, ← read]
    exact ⟨b3_reduced, b3_decodes⟩

private theorem other_slot_apart {s : Cpu} (valid : (stack s).Valid) {a b : Slot}
    (different : a ≠ b) : (stackSlot s a).Disjoint (stackSlot s b) := by
  have order : 56 + a.offset + 32 ≤ 56 + b.offset ∨ 56 + b.offset + 32 ≤ 56 + a.offset := by
    cases a <;> cases b <;> first | contradiction | (left; decide) | (right; decide)
  have fa := (slot_fits a).trans (by decide : 504 ≤ 560)
  have fb := (slot_fits b).trans (by decide : 504 ≤ 560)
  rcases order with before | after
  · exact regionSlices_disjoint _ _ _ _ _ valid before fb
  · intro p hit
    exact regionSlices_disjoint _ _ _ _ _ valid after fa p ⟨hit.2, hit.1⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem child_path {base : Val} {inv : Invocation base} {stage : Stage} {t : Cpu}
    (pc : t.rip = imageAddress base (.child stage.operation))
    (image : loaded (childInstructions stage.operation) (imageAddress base (.child stage.operation)) t)
    (arith : FieldAccess t) (mult : CallGrants inv.authority t) (small : Windows inv.authority t) :
    ∃ events, LinkedReplay (familyAt base) inv.authority t events (execute (childCode stage.operation) t) ∧
      events.length = childSteps stage.operation ∧
      ChildWitness base inv.authority t stage.operation events := by
  have running := (child_effect stage.operation _ arith).live
  have code := inv.code (.child stage.operation)
  cases hop : stage.operation
  · rw [hop] at pc image code running
    obtain ⟨events, replay, count, raw⟩ := linear_child_replay (op := .add) (.inl rfl) pc image code small running
    exact ⟨events, replay, count, .linear (.inl rfl) raw⟩
  · rw [hop] at pc image code running
    obtain ⟨events, replay, count, raw⟩ := linear_child_replay (op := .sub) (.inr rfl) pc image code small running
    exact ⟨events, replay, count, .linear (.inr rfl) raw⟩
  · rw [hop] at pc image code running
    have inputs : InputValues t := by
      refine ⟨arith.live, ?_, ?_⟩
      · rw [arith.mulModulus, arith.inverse]
        exact ⟨prime_positive, by decide +kernel⟩
      · rw [arith.mulRight, arith.mulModulus]
        exact arith.right
    have rights := Crypto.P256.ModMul.X86_64.call_grants pc inputs mult
    have zero : t.rip = imageAddress base (.child .mul) + BitVec.ofNat 64 0 := by simpa using pc
    obtain ⟨events, run⟩ := Crypto.P256.ModMul.X86_64.fragment_replay
      Crypto.P256.ModMul.X86_64.image_checked zero image ⟨code.code, code.separate⟩ rights running
    refine ⟨events, lift_mul_child run, run.event_count.trans (child_length .mul), ?_⟩
    rw [run.observes]
    exact .product pc inputs

theorem stage_run {base : Val} (inv : Invocation base) {s : Cpu} {stage : Stage} {offset : Nat}
    {map mapNext : SlotMap} (member : (stage, offset) ∈ stageSites)
    (state : BodyState inv s (base + BitVec.ofNat 64 (stageStart stage offset)))
    (images : ∀ i, loaded (imageBytes i) (imageAddress base i) s)
    (view : LocalView inv.cpu s.mem map) (updated : applyMap map stage = some mapNext) :
    let out := stageOut stage offset s
    ∃ events, LinkedReplay (familyAt base) inv.authority s events out ∧
      events.length = 5 + childSteps stage.operation ∧
      BodyState inv out (continueAt base offset) ∧
      LocalView inv.cpu out.mem mapNext ∧
      StageWitness inv stage offset s events ∧
      (∀ p, ¬ (nested inv.cpu).Contains p → ¬ (stackSlot inv.cpu stage.result).Contains p →
        out.mem.read p = s.mem.read p) := by
  classical
  cases la : readMap map stage.left with
  | none => simp [applyMap, la] at updated
  | some a =>
    cases rb : readMap map stage.right with
    | none => simp [applyMap, la, rb] at updated
    | some b =>
      simp only [applyMap, la, rb] at updated
      change some (fun i => if i = stage.result then some (stage.operation.eval a b) else map i) = some mapNext at updated
      have exactMap := Option.some.inj updated
      subst mapNext
      let t := callee stage offset s
      let out := stageOut stage offset s
      have prepared := arguments_effect stage s state.live
      have entered : Called stage base offset s t :=
        call_effect stage offset member state.pcAt prepared (target_canonical inv _)
      have placement := call_regions state entered
      have left := operand_value state view stage.left la
      have right := operand_value state view stage.right rb
      have access := placement.fieldAccess state member entered left.1 right.1
      have result := return_effect entered access
      have slot : Crypto.Kzg.FrMul.X86_64.DataPermitted inv.authority
          ⟨true, s.regs.get .rsp - 8#64, 8⟩ := by
        have address := congrArg Region.base (nested_link t)
        change t.regs.get .rsp = (mulStack t).base + BitVec.ofNat 64 48 at address
        rw [← entered.stack, address, placement.stack]
        have write : Writable inv.authority (nested inv.cpu) :=
          fun p hp => inv.stackWrite p (nested_within inv p hp)
        exact write.window (nested_valid inv) 48 8 (by change 48 + 8 ≤ 56; decide)
      have front := linked_call stage offset member state.pcAt prepared (images .wrapper)
        (inv.code .wrapper) slot
      obtain ⟨child, after, count, witness⟩ := child_path entered.pc
        (front.keeps_code (inv.code (.child stage.operation)) (images (.child stage.operation)))
        access placement.grants.1 placement.grants.2
      have frame (p : Val) (nested : ¬ (X86_64.nested inv.cpu).Contains p)
          (resultSlot : ¬ (stackSlot inv.cpu stage.result).Contains p) :
          out.mem.read p = s.mem.read p := by
        exact result.frame p (placement.stack ▸ nested) (placement.result ▸ resultSlot)
      have stay : BodyState inv out (continueAt base offset) := by
        refine ⟨result.pc, result.live, result.stack.trans state.stackAt, ?_, ?_, ?_, ?_⟩
        · exact (result.saved 0).trans state.destinationAt
        · exact (result.saved 5).trans state.modulusAt
        · exact (result.saved 4).trans state.b3At
        · intro p outside
          exact (frame p (fun hit => outside (nested_within inv p hit))
            (fun hit => outside (slot_within inv.stackValid _ p hit))).trans (state.readonly p outside)
      refine ⟨callTrace stage offset s ++ child, front.append after, ?_, stay, ?_,
        ⟨state, entered, child, rfl, witness⟩, frame⟩
      · rw [List.length_append, count]
        congr 1
      · intro i v wanted
        by_cases here : i = stage.result
        · subst i
          simp only [if_true] at wanted
          have expect := Option.some.inj wanted
          have dest : t.regs.get .rdi = (stackSlot inv.cpu stage.result).base := congrArg Region.base placement.result
          have value := result.value
          rw [dest, placement.left, placement.right, call_argument_value entered placement,
            call_argument_value entered placement] at value
          change ValueAt out.mem (stackSlot inv.cpu stage.result).base < prime ∧
            montgomeryDecode (ValueAt out.mem (stackSlot inv.cpu stage.result).base) = v
          rw [value]
          refine ⟨residue_reduced .., (montgomery_residue _ _ _ right.1).trans ?_⟩
          rw [left.2, right.2, expect]
        · simp only [if_neg here] at wanted
          have same := read_value_agree (slot_valid inv.stackValid i) 0 (by decide : 0 + 32 ≤ 32)
            (fun p hit => frame p
              (fun inChild => child_slot_apart inv.stackValid i p ⟨inChild, hit⟩)
              (fun inResult => other_slot_apart inv.stackValid here p ⟨hit, inResult⟩))
          have value : ValueAt out.mem (stackSlot inv.cpu i).base =
              ValueAt s.mem (stackSlot inv.cpu i).base := by simpa using same
          change ValueAt out.mem (stackSlot inv.cpu i).base < prime ∧
            montgomeryDecode (ValueAt out.mem (stackSlot inv.cpu i).base) = v
          rw [value]
          exact view _ _ wanted

end Discv5.Imported.Secp256k1PointAdd.X86_64
