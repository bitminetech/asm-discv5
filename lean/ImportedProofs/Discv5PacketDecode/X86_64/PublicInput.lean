import ImportedProofs.Discv5PacketDecode.X86_64.DecodeEffect

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.X86_64 (Event ReportedAccess byteView_read64)
open Crypto.Reference (aes128CtrRequired)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

structure SameInput (s t : Cpu) : Prop where
  stack : s.regs.rsp = t.regs.rsp
  packet : s.regs.rdi = t.regs.rdi
  nodeId : s.regs.rsi = t.regs.rsi
  header : s.regs.rdx = t.regs.rdx
  continuation : s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem prologue_public {s t : Cpu} (same : SameInput s t) (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    linearEvents prologue s = linearEvents prologue t := by
  simp only [linearEvents, prologue, step_save, step_reserve, step_move, liveS, liveT]
  simp [pc, Regs.set, Regs.get, same.stack, same.packet, Crypto.HMACSHA256.X86_64.localAccesses, save,
    reserve, move, loadWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset, Size.bytes]

private theorem pops_public (pops : List (GPR × Nat))
    (nonStack : ∀ q ∈ pops, GPR.rsp ≠ q.1)
    {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    linearEvents (pops.map (fun q => restoreReg q.1 q.2) ++ [returnInst]) s =
      linearEvents (pops.map (fun q => restoreReg q.1 q.2) ++ [returnInst]) t := by
  induction pops generalizing s t with
  | nil =>
    simp only [List.map_nil, List.nil_append, linearEvents, pc]
    have observe (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state returnInst =
        some [⟨false, state.regs.get .rsp, 8⟩] := rfl
    rw [observe, observe, sp]
  | cons head tail ih =>
    have nonStackHead := nonStack head (List.mem_cons_self ..)
    have observe (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state (restoreReg head.1 head.2) =
        some [⟨false, state.regs.get .rsp, 8⟩] := rfl
    simp only [List.map_cons, List.cons_append, linearEvents, observe, pc, sp, true_and, List.cons.injEq]
    apply ih (fun q h => nonStack q (.tail _ h))
    · rw [step_restore _ liveS _ _ nonStackHead, step_restore _ liveT _ _ nonStackHead, pc]
    · rw [step_restore _ liveS _ _ nonStackHead, step_restore _ liveT _ _ nonStackHead]
      simp [Regs.get_set_ne, Ne.symm nonStackHead, sp]
    · rw [step_restore _ liveS _ _ nonStackHead]; exact liveS
    · rw [step_restore _ liveT _ _ nonStackHead]; exact liveT

theorem restore_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    linearEvents (restore ++ [returnInst]) s = linearEvents (restore ++ [returnInst]) t := by
  let pops : List (GPR × Nat) := [(.r15, 2), (.r14, 2), (.r13, 2), (.r12, 2), (.rbp, 1), (.rbx, 1)]
  change linearEvents (release :: (pops.map (fun q => restoreReg q.1 q.2) ++ [returnInst])) s =
    linearEvents (release :: (pops.map (fun q => restoreReg q.1 q.2) ++ [returnInst])) t
  have noAccess (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state release = some [] := rfl
  simp only [linearEvents, pc, noAccess, List.cons.injEq, true_and]
  apply pops_public pops (by decide)
  · rw [step_release _ liveS, step_release _ liveT, pc]
  · rw [step_release _ liveS, step_release _ liveT]
    simp [sp]
  · rw [step_release _ liveS]; exact liveS
  · rw [step_release _ liveT]; exact liveT

theorem CtrReady.public {p : Program} {a b s t : Cpu} {packet : ByteArray} {node : NodeId}
    {ivA ivB : Block} (left : CtrReady p a s packet node ivA) (right : CtrReady p b t packet node ivB)
    (same : SameInput a b) : WrapperPublic s t := by
  refine ⟨⟨left.pc.trans right.pc.symm, ?_⟩, left.capacity.trans right.capacity.symm, ?_, ?_⟩
  · intro r h
    simp only [wrapperPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · rw [left.ptr.stack, right.ptr.stack]
      exact congrArg (· - 1120#64) same.stack
    · rw [left.ptr.key, right.ptr.key]
      exact same.nodeId
    · rw [left.ptr.counter, right.ptr.counter]
      exact same.header
    · rw [left.ptr.input, right.ptr.input]
      exact congrArg (· - 1112#64) same.stack
    · rw [left.ptr.output, right.ptr.output]
      exact congrArg (fun sp : Val => sp - 1112#64 + 520#64) same.stack
  · exact (by simpa only [wrapperInputCount, ← byteView_read64] using left.input.count.trans right.input.count.symm)
  · exact (by simpa only [← byteView_read64] using left.input.offset.trans right.input.offset.symm)

theorem ctr_success_events {base : Val} (a b : WrapperInvocation base)
    (same : WrapperPublic a.cpu b.cpu)
    (room : 24 + a.input.bytes.size ≤ a.capacity) :
    wrapperSuccessEvents a.cpu = wrapperSuccessEvents b.cpu := by
  have roomA : 24 + (wrapperInputCount a.cpu).toNat ≤ (wrapperOutputCapacity a.cpu).toNat := by
    have count := a.inputEncoding.count
    rw [← byteView_read64] at count
    change wrapperInputCount a.cpu = BitVec.ofNat 64 a.input.bytes.size at count
    have limit : a.input.bytes.size < 2^64 := by
      have valid := a.regions.grants.entry.inputValid
      have extent := a.inputSize
      have layout := a.inputLayout
      change (wrapperInputRegion a.cpu a.inputExtent).base.toNat + a.inputExtent ≤ 2 ^ 64 at valid
      unfold Crypto.Reference.ByteList.WellFormed at layout
      omega
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
    exact room
  have roomB : 24 + (wrapperInputCount b.cpu).toNat ≤ (wrapperOutputCapacity b.cpu).toNat := by
    rwa [← same.count, ← same.capacity]
  have accessA := wrapper_success_access_of_regions base a.authority a.cpu a.regions a.key a.live a.pc
    roomA a.keyEncoding a.image a.literals
  have accessB := wrapper_success_access_of_regions base b.authority b.cpu b.regions b.key b.live b.pc
    roomB b.keyEncoding b.image b.literals
  have count (c : WrapperInvocation base) : c.input.bytes.size = (wrapperInputCount c.cpu).toNat := by
    have value := c.inputEncoding.count
    rw [← byteView_read64] at value
    change wrapperInputCount c.cpu = BitVec.ofNat 64 c.input.bytes.size at value
    have limit : c.input.bytes.size < 2^64 := by
      have valid := c.regions.grants.entry.inputValid
      have extent := c.inputSize
      have layout := c.inputLayout
      change (wrapperInputRegion c.cpu c.inputExtent).base.toNat + c.inputExtent ≤ 2 ^ 64 at valid
      unfold Crypto.Reference.ByteList.WellFormed at layout
      omega
    rw [value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  have bytes (c : WrapperInvocation base) (i : Nat) (fit : i < c.input.bytes.size) :
      c.cpu.mem.read (Crypto.ChaCha20.atByte (wrapperSource c.cpu) i) = c.input.bytes[i].toBitVec := by
    have data := c.inputEncoding.bytes ⟨i, fit⟩
    have offset := c.inputEncoding.offset
    rw [← byteView_read64] at offset
    rw [Crypto.X86_64.byteView_read] at data
    change c.cpu.mem.read (c.cpu.regs.get .rdx + BitVec.ofNat 64 (c.input.offset + i)) = _ at data
    unfold Crypto.ChaCha20.atByte wrapperSource
    rw [offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (getElem!_pos c.input.bytes i fit) ▸ data
  exact wrapper_success_public_trace base same a.pc a.live b.live roomA a.key b.key a.input.bytes b.input.bytes
    (count a) (count b) a.keyEncoding b.keyEncoding (bytes a) (bytes b) accessA accessB

theorem ctr_success_scheduled {base : Val} (c : WrapperInvocation base) (env : c.Environment)
    (room : aes128CtrRequired c.input ≤ c.capacity) :
    ∃ out, CtrScheduledRun base c.authority env 0 c.cpu (wrapperSuccessEvents c.cpu) out ∧
      (wrapperSuccessEvents c.cpu).length ≤ c.bound ∧ WrapperResult c out ∧
      ∀ e ∈ wrapperSuccessEvents c.cpu, CallAccess c.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, run, ticks, result, grants⟩ := wrapper_scheduled c env
  let events := if c.capacity < aes128CtrRequired c.input then wrapperRejectEvents c.cpu
    else wrapperSuccessEvents c.cpu
  change CtrScheduledRun base c.authority env 0 c.cpu events out at run
  change events.length ≤ c.bound at ticks
  change ∀ e ∈ events, CallAccess c.scope (ReportedAccess e.1 e.2.1 e.2.2) at grants
  have exactEvents : events = wrapperSuccessEvents c.cpu := if_neg (Nat.not_lt.mpr room)
  rw [exactEvents] at run ticks grants
  exact ⟨out, run, ticks, result, grants⟩

end Discv5.PacketDecode.X86_64
