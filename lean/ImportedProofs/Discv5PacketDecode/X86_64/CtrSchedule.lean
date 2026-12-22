import ImportedProofs.Discv5PacketDecode.X86_64.CtrCall
import Proofs.AES128CTR.X86PlatformFrame

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.AES128CTR.X86_64
open Crypto.X86_64 (Environment Event MemoryEffect ObservedByte ReportedAccess platformState)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_inside)
open Crypto.X86_64 (byteView)

structure CtrScopeInside (outer inner : BorrowScope) : Prop where
  read : ∀ address, inner.protected address → outer.protected address
  write : ∀ address, inner.exclusive address → outer.exclusive address

theorem Entry.ctr_scope_inside {p : Program} {a : Authority} {initial child : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (ptr : CtrPointers initial child) :
    CtrScopeInside (p.scope initial packet.size) (wrapperScope p.ctr child 520 520) := by
  have stack := entry.stack_valid
  have input (x) (h : (wrapperInputRegion child 520).Contains x) : (stackRegion initial).Contains x :=
    regionSlice_inside _ _ _ stack (by simp [stackRegion]) x (ptr.inputRegion ▸ h)
  have output (x) (h : (wrapperOutputRegion child 520).Contains x) : (stackRegion initial).Contains x :=
    regionSlice_inside _ _ _ stack (by simp [stackRegion]) x (ptr.outputRegion ▸ h)
  have allocation (x) (h : (wrapperAllocation child).Contains x) : (stackRegion initial).Contains x :=
    regionSlice_inside _ _ _ stack (by simp [stackRegion]) x (ptr.allocation ▸ h)
  have key (x) (h : (expandKeyRegion child).Contains x) : (nodeIdRegion initial).Contains x :=
    regionSlice_inside _ _ _ entry.nodePlaced (by simp [nodeIdRegion]) x (ptr.keyRegion ▸ h)
  have counter (x) (h : (ctrCounterRegion child).Contains x) : (headerRegion initial).Contains x :=
    regionSlice_inside _ _ _ entry.headerPlaced (by simp [headerRegion]) x (ptr.counterRegion ▸ h)
  constructor
  · intro x held
    rcases held with (k | v | i | c | l) | (s | o)
    · exact .inl (.inr (.inl (key x k)))
    · exact .inr (.inl (counter x v))
    · exact .inr (.inr (input x i))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr c)))))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl l)))))
    · exact .inr (.inr (allocation x s))
    · exact .inr (.inr (output x o))
  · intro x h
    exact .inr (h.elim (allocation x) (output x))

def CtrScopeInside.environment {outer inner : BorrowScope} (inside : CtrScopeInside outer inner)
    (peer : Environment outer) (tick : Nat) : Environment inner where
  memory i state := peer.memory (tick + i) state
  event i state := peer.event (tick + i) state
  keeps i state x h := peer.keeps (tick + i) state x (inside.read x h)
  permitted i state :=
    let grants := peer.permitted (tick + i) state
    ⟨fun x h => grants.1 x (inside.write x h), fun x h => grants.2.1 x (inside.read x h),
      fun x h => grants.2.2.1 x (inside.read x h), fun x h => grants.2.2.2 x (inside.read x h)⟩

private theorem ctr_write_effect (op : Instr) (s : Cpu) (data : List DataAccess)
    (known : CtrLocalForm op) (live : s.ms = none) (seen : ctrAccesses s op = some data) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (X86.step op s).mem = effect.apply s.mem := by
  cases known with
  | scalar shape =>
    obtain ⟨effect, touches, mem, _⟩ :=
      Crypto.X86_64.scalar_memory_effect op s s.mem data shape (ctr_scalar_accesses shape ▸ seen)
        (fun _ _ => rfl)
    exact ⟨effect, touches, mem⟩
  | call displacement shape =>
    subst op
    obtain ⟨effect, touches, mem, _⟩ :=
      (DecoderForm.branchLink displacement rfl).memory_effect s s.mem data live seen (fun _ _ => rfl)
    exact ⟨effect, touches, mem⟩
  | select shape =>
    subst op
    refine ⟨.none, fun _ h => h.elim, ?_⟩
    simp [X86.step, Cpu.stopped, live, MemoryEffect.apply, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip]
  | lastRound shape =>
    subst op
    rw [step_setcc_reg .ne .rdx live]
    exact ⟨.none, fun _ h => h.elim, rfl⟩
  | complement r shape =>
    subst op
    rw [step_not_reg .q r live]
    exact ⟨.none, fun _ h => h.elim, rfl⟩

theorem ctr_scope_frame {base : Val} {a : Authority} {scope accessScope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s out : Cpu} {events : List Event} (run : CtrScheduledRun base a env tick s events out)
    (access : ∀ e ∈ events, CallAccess accessScope (ReportedAccess e.1 e.2.1 e.2.2))
    {held : Val → Prop}
    (stable : ∀ i state x, held x → (env.memory i state).read x = state.mem.read x) :
    ∀ x, held x → ¬accessScope.exclusive x → out.mem.read x = s.mem.read x := by
  induction run with
  | nil => exact fun _ _ _ => rfl
  | @step tick s out routine op tail data live fetched form seen grants race rest ih =>
    intro x owns readonly
    have observed := (ctr_accesses_overlay s (env.memory tick s) op).trans seen
    obtain ⟨effect, writes, applied⟩ := ctr_write_effect op {s with mem := env.memory tick s} data form live observed
    have current := access _ List.mem_cons_self
    have untouched (hit : effect.touches x) : False := readonly (current.2.1 x (writes x hit))
    have final := ih (fun e h => access e (.tail _ h)) x owns readonly
    rw [applied, effect.frame _ _ untouched] at final
    exact final.trans (stable tick s x owns)

theorem ctr_keeps_platform {base : Val} {a : Authority} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s out : Cpu} {events : List Event} (run : CtrScheduledRun base a env tick s events out) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | @step tick s out routine op tail data live fetched form seen grants race rest ih =>
    exact ih.trans (form.platform {s with mem := env.memory tick s} live)

theorem Entry.unmask_call {p : Program} {a : Authority} {initial child : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} {iv : EthLibPacket.Cryptography.Aes.Block}
    (entry : Entry p a initial packet node) (ready : CtrReady p initial child packet.bytes node iv)
    (continuation : Discv5.Copy.X86_64.continuation child = p.wrapper + 192#64)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ (out : Cpu) (events : List Event) (call : WrapperInvocation p.ctr) (inner : call.Environment),
      call.cpu = child ∧ call.authority = ctrAuthority p.ctr child a ∧
      (∀ i s, inner.memory i s = peer.memory (tick + i) s) ∧
      (∀ i s, inner.event i s = peer.event (tick + i) s) ∧
      CtrScheduledRun p.ctr call.authority inner 0 call.cpu events out ∧ events.length ≤ ctrBudget (maskInput packet.bytes).bytes.size ∧
      WrapperResult call out ∧ call.scope = wrapperScope p.ctr child 520 520 ∧ platformState out = platformState child ∧
      EncodedByteList (byteView out.mem) (child.regs.get .rcx) (maskOutput packet.bytes node iv) ∧
      (∀ e ∈ events, CallAccess (p.scope initial packet.size) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∀ x, (p.scope initial packet.size).protected x →
        ¬call.scope.exclusive x → out.mem.read x = child.mem.read x) ∧
      events = wrapperSuccessEvents child := by
  obtain ⟨call, cpu, auth, scope, referenceEq, room, input⟩ := entry.ctr_invocation ready
  have inside : CtrScopeInside (p.scope initial packet.size) call.scope := scope.symm ▸
    entry.ctr_scope_inside ready.ptr
  let inner : call.Environment := inside.environment peer tick
  have apart (r : CtrRoutine) (i : Nat) (inside : i < Crypto.Keccak256.byteLength r.bytes) :
      call.cpu.mem.readSize .q (call.cpu.regs.get .rsp) ≠ p.ctr + BitVec.ofNat 64 (r.offset + i) := by
    rw [cpu]
    change Discv5.Copy.X86_64.continuation child ≠ _
    rw [continuation]
    exact return_outside_ctr ready.images r i inside
  obtain ⟨out, ran, bound, result, grants⟩ := ctr_success_scheduled call inner room apart
  have bounded : (wrapperSuccessEvents call.cpu).length ≤ ctrBudget (maskInput packet.bytes).bytes.size := by
    simpa only [WrapperInvocation.bound, input, ctrBudget] using bound
  have output := (result.output (maskOutput packet.bytes node iv)
    (congrArg Prod.snd referenceEq)).2.2
  have platform := ctr_keeps_platform ran
  rw [cpu] at platform output
  have frame := ctr_scope_frame ran grants
    (held := (p.scope initial packet.size).protected) (fun i s x h => peer.keeps (tick + i) s x h)
  refine ⟨out, wrapperSuccessEvents call.cpu, call, inner, cpu, auth, fun _ _ => rfl, fun _ _ => rfl, ran, bounded, result, scope,
    platform, output, ?_, ?_, congrArg wrapperSuccessEvents cpu⟩
  · intro e present
    obtain ⟨r, w, release, protect⟩ := grants e present
    exact ⟨fun x h => inside.read x (r x h), fun x h => inside.write x (w x h), release, protect⟩
  · intro x held readonly
    simpa only [cpu] using frame x held readonly

end Discv5.PacketDecode.X86_64
