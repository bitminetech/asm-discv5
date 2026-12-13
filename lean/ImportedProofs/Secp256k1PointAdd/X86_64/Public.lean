import ImportedProofs.Secp256k1PointAdd.X86_64.Functional
import Proofs.AES128CTR.X86FrameTrace
import ImportedProofs.Secp256k1PointAffine.X86_64.Replay

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.Poly1305.X86_64 (localAccesses callerEnter caller_enter_execution entered_caller_state)
open Crypto.P256.ModPow.X86_64 (checkForm linear copy_public copy_control)
open Crypto.P256.ModAdd.X86_64 (addressRegisters)
open Crypto.P256.ModMul.X86_64 (PublicPointers)
open Crypto.AES128CTR.X86_64 (PublicRegisters caller_enter_public caller_return_public)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (plain_public)

structure SamePublic {base : Val} (a b : Invocation base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  source : ∀ input : Input, a.cpu.regs.get input.register = b.cpu.regs.get input.register
  destination : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

private theorem ChildWitness.public {base : Val} {a b : Crypto.Baseline.Authority} {s t : Cpu}
    {op : Operation} {left right : List Event}
    (first : ChildWitness base a s op left) (second : ChildWitness base b t op right)
    (samePC : s.rip = t.rip) (same : PublicPointers s t) : left = right := by
  cases first with
  | linear small lr =>
    cases second with
    | linear _ rr =>
      apply lr.public_trace rr (linear_child_checked small).2
      refine ⟨samePC, ?_⟩
      intro r hr
      simp only [addressRegisters, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact same.result
      · exact same.left
      · exact same.right
      · exact same.table
      · exact same.stack
    | product => rcases small with h | h <;> contradiction
  | product pc inputs =>
    cases second with
    | linear small => rcases small with h | h <;> contradiction
    | product pc' inputs' =>
      exact Crypto.P256.ModMul.X86_64.public_trace pc pc' inputs inputs' same

private theorem arguments_plain (stage : Stage) :
    ∀ i ∈ arguments stage, checkForm i = true ∧ linear i = true ∧ ∀ s, localAccesses s i = some [] := by
  rcases stage with ⟨op, result, left, right⟩
  cases left <;> cases right <;> intro i hi <;>
    simp only [arguments, List.mem_cons, List.not_mem_nil, or_false] at hi
  all_goals
    rcases hi with rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem StageWitness.public {base : Val} {a b : Invocation base} {s t : Cpu}
    {stage : Stage} {offset : Nat} {first second : List Event} (same : SamePublic a b)
    (lhs : StageWitness a stage offset s first) (rhs : StageWitness b stage offset t second) :
    first = second := by
  obtain ⟨ls, lc, l, rfl, lw⟩ := lhs
  obtain ⟨rs, rc, r, rfl, rwitness⟩ := rhs
  have p := arguments_effect stage s ls.live
  have q := arguments_effect stage t rs.live
  have startPC := ls.pcAt.trans rs.pcAt.symm
  have stack : s.regs.get .rsp = t.regs.get .rsp := by rw [ls.stackAt, rs.stackAt, same.stack]
  have argument (op : Operand) : operandPointer s op = operandPointer t op := by
    cases op with
    | localSlot slot => unfold operandPointer; rw [stack]
    | b3 => exact ls.b3At.trans rs.b3At.symm
  have cTrace : callTrace stage offset s = callTrace stage offset t := by
    unfold callTrace ready
    rw [plain_public startPC p.live q.live (arguments_plain stage), p.pc, q.pc, startPC, stack]
  have calleePublic : PublicPointers (callee stage offset s) (callee stage offset t) := by
    constructor
    · rw [lc.stack, rc.stack, stack]
    · rw [lc.output, rc.output, stack]
    · exact lc.left.trans ((argument _).trans rc.left.symm)
    · exact lc.right.trans ((argument _).trans rc.right.symm)
    · rw [lc.modulus, rc.modulus, ls.modulusAt, rs.modulusAt]
  rw [cTrace, lw.public rwitness (lc.pc.trans rc.pc.symm) calleePublic]

theorem BodyWalk.public {base : Val} {a b : Invocation base} {sites : List (Stage × Nat)}
    {s t x y : Cpu} {left right : List Event} (same : SamePublic a b)
    (lhs : BodyWalk a sites s left x) (rhs : BodyWalk b sites t right y) : left = right := by
  induction lhs generalizing t y right with
  | nil => cases rhs; rfl
  | step stage offset tail head witness count next rest ih =>
    cases rhs with
    | step _ _ _ rh rwitness _ _ rrest =>
      rw [witness.public same rwitness, ih rrest]

private theorem setup_plain :
    ∀ op ∈ setup, checkForm op = true ∧ linear op = true ∧ ∀ u, localAccesses u op = some [] := by
  intro op member
  simp only [setup, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem entry_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    publicEvents entry a.cpu = publicEvents entry b.cpu := by
  have pc := a.pc.trans b.pc.symm
  have openA := opened a.cpu a.live
  have openB := opened b.cpu b.live
  let oa := openedAt a.cpu
  let ob := openedAt b.cpu
  have openedPC : oa.rip = ob.rip := by rw [show oa.rip = _ from openA.pc, show ob.rip = _ from openB.pc, pc]
  have openedSP : oa.regs.get .rsp = ob.regs.get .rsp := by rw [show oa.regs.get .rsp = _ from openA.stack,
    show ob.regs.get .rsp = _ from openB.stack, same.stack]
  have openedIn (input : Input) : oa.regs.get input.register = ob.regs.get input.register :=
    (openA.source input).trans ((same.source input).trans (openB.source input).symm)
  have first : publicEvents (captureSide .first) oa = publicEvents (captureSide .first) ob :=
    copy_public .rsi .rsp 0 0 captureLoads (captureStores .first) 12 openA.live openB.live
      (by decide) (by decide) openedPC (openedIn .first) openedSP
  have ca := copy_control oa .rsi .rsp 0 0 captureLoads (captureStores .first) 12 openA.live (by decide)
  have cb := copy_control ob .rsi .rsp 0 0 captureLoads (captureStores .first) 12 openB.live (by decide)
  have second : publicEvents (captureSide .second) (capturedAt .first oa) =
      publicEvents (captureSide .second) (capturedAt .first ob) :=
    copy_public .rdx .rsp 0 96 captureLoads (captureStores .second) 12 ca.live cb.live
      (by decide) (by decide) (by rw [show (capturedAt .first oa).rip = _ from ca.pc,
        show (capturedAt .first ob).rip = _ from cb.pc, openedPC])
      ((ca.regs .rdx (by decide)).trans ((openedIn .second).trans (cb.regs .rdx (by decide)).symm))
      ((ca.regs .rsp (by decide)).trans (openedSP.trans (cb.regs .rsp (by decide)).symm))
  have captureTrace : publicEvents capture (openedAt a.cpu) = publicEvents capture (openedAt b.cpu) := by
    simp only [capture, publicEvents_append]
    exact congrArg₂ List.append first second
  have frameA := entered_caller_state a.cpu 456 7
  have frameB := entered_caller_state b.cpu 456 7
  have setupPC : (execute (callerEnter 456 7) a.cpu).rip = (execute (callerEnter 456 7) b.cpu).rip := by
    rw [caller_enter_execution _ _ _ a.live, caller_enter_execution _ _ _ b.live, frameA.2.1, frameB.2.1, pc]
  have stackTrace : publicEvents (callerEnter 456 7) a.cpu = publicEvents (callerEnter 456 7) b.cpu :=
    caller_enter_public 456 7 pc same.stack a.live b.live
  have setupTrace : publicEvents setup (execute (callerEnter 456 7) a.cpu) =
      publicEvents setup (execute (callerEnter 456 7) b.cpu) :=
    plain_public setupPC openA.live openB.live setup_plain
  unfold openedAt at captureTrace
  simp only [entry_shape, publicEvents_append, stackTrace, setupTrace, captureTrace]

theorem SerialEffect.public_trace {base : Val} {a b : Invocation base} {ea eb : List Event} {x y : Cpu}
    (first : SerialEffect a ea x) (same : SamePublic a b) (second : SerialEffect b eb y) :
    ea = eb := by
  obtain ⟨sa, arithA, walkA, left, pubA, _, rfl⟩ := first.phases.decompose
  obtain ⟨sb, arithB, walkB, right, pubB, _, rfl⟩ := second.phases.decompose
  have publishing : publicEvents publish sa = publicEvents publish sb := copy_public (s := sa) (t := sb) .rsp .rbx 352 0
    (fun _ => 8) (fun i => if i = 0 then 3 else 4) 12 left.live right.live (by decide) (by decide)
    (left.pcAt.trans right.pcAt.symm) (by rw [left.stackAt, right.stackAt, same.stack])
    (by rw [left.destinationAt, right.destinationAt, same.destination])
  have tail : publicEvents unwind (publishedAt sa) = publicEvents unwind (publishedAt sb) :=
    caller_return_public 456 7 (pubA.pc.trans pubB.pc.symm)
      (by rw [pubA.stack, pubB.stack, same.stack]) pubA.live pubB.live
  rw [entry_public same, walkA.public same walkB, publishing, tail]

end Discv5.Imported.Secp256k1PointAdd.X86_64
