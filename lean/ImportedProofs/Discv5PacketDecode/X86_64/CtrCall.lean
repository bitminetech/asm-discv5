import ImportedProofs.Discv5PacketDecode.X86_64.CtrRegions
import ImportedProofs.Discv5PacketDecode.X86_64.CtrReturnSite
import ImportedProofs.Discv5SendWhoareyouX86_64.MaskDeterministic

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.Reference (aes128Ctr aes128CtrRequired)
open Crypto.X86_64 (Event Environment ReportedAccess byteView byteView_read64)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5 (NodeId maskingKey)
open EthLibPacket.Cryptography.Aes (Block)

def maskInput (packet : ByteArray) : ByteList := ⟨520, 24, ⟨(masked packet).toArray⟩⟩

def maskOutput (packet : ByteArray) (node : NodeId) (iv : Block) : ByteList :=
  ⟨520, 24, unmasked node iv (maskInput packet).bytes⟩

theorem mask_input_count (packet : ByteArray) :
    (maskInput packet).bytes.size = min 496 (packet.size - 16) := by
  change (masked packet).toArray.size = _
  rw [List.size_toArray, masked_length]

theorem mask_input_wf (packet : ByteArray) : (maskInput packet).WellFormed := by
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 520 ∧ (maskInput packet).bytes.size ≤ 496
  exact ⟨by decide, by decide, by decide, mask_input_count packet ▸ Nat.min_le_left _ _⟩

def ctrBudget (n : Nat) : Nat :=
  40 + expandBudget + (26 + (229 + encrypt4Budget) * ((n + 63) / 64))

structure CtrReady (p : Program) (initial child : Cpu) (packet : ByteArray) (node : NodeId) (iv : Block) : Prop where
  ptr : CtrPointers initial child
  live : child.ms = none
  pc : child.rip = p.ctr
  images : Images p child
  key : ∀ i : Fin 16, child.mem.read (Crypto.ChaCha20.atByte (child.regs.get .rdi) i.val) =
    (maskingKey node)[i].toBitVec
  counter : ∀ i : Fin 16, child.mem.read (Crypto.ChaCha20.atByte (child.regs.get .rsi) i.val) =
    iv[i].toBitVec
  input : EncodedByteList (byteView child.mem) (child.regs.get .rdx) (maskInput packet)
  capacity : wrapperOutputCapacity child = 520#64
  returnCanonical : canonical (child.mem.readSize .q (child.regs.get .rsp)) = true

theorem Entry.ctr_invocation {p : Program} {a : Authority} {initial child : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : CtrReady p initial child packet.bytes node iv) :
    ∃ call : WrapperInvocation p.ctr, call.cpu = child ∧
      call.authority = ctrAuthority p.ctr child a ∧ call.scope = wrapperScope p.ctr child 520 520 ∧
      call.reference = (0, some (maskOutput packet.bytes node iv)) ∧
      aes128CtrRequired call.input ≤ call.capacity ∧ call.input = maskInput packet.bytes := by
  have countFit : (maskInput packet.bytes).bytes.size ≤ 496 := (mask_input_wf packet.bytes).2.2.2
  have countSmall : (maskInput packet.bytes).bytes.size < 2^64 := by
    omega
  have offset : child.mem.readSize .q (child.regs.get .rdx + 8#64) = 24#64 := by
    simpa only [← byteView_read64] using ready.input.offset
  have count : wrapperInputCount child = BitVec.ofNat 64 (maskInput packet.bytes).bytes.size := by
    simpa only [wrapperInputCount, ← byteView_read64] using ready.input.count
  have inputRoom : (child.mem.readSize .q (child.regs.get .rdx + 8#64)).toNat +
      (wrapperInputCount child).toNat ≤ 520 := by
    simp only [offset, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countSmall]
    change 24 + (maskInput packet.bytes).bytes.size ≤ 520
    exact Nat.add_le_add_left countFit 24
  have outputRoom : (wrapperOutputCapacity child).toNat ≤ 520 := by rw [ready.capacity]; decide
  let call : WrapperInvocation p.ctr :=
    ⟨child, ctrAuthority p.ctr child a, maskingKey node, maskInput packet.bytes, 520, 520,
      entry.ctr_regions ready.ptr inputRoom outputRoom, mask_input_wf _, rfl.le, ready.input, ready.key,
      by simpa [wrapperPC, ctrOffset] using ready.pc, ready.live, ready.returnCanonical, entry.ctrPlaced,
      ready.images.ctr, ctr_code_authority entry.ctrRights, ready.images.literals,
      ctr_authority_scoped p.ctr child a⟩
  have counter : call.counter = iv := by
    apply Vector.ext
    intro i hi
    simp only [WrapperInvocation.counter, call, Vector.getElem_ofFn]
    rw [ready.counter ⟨i, hi⟩]
    rfl
  refine ⟨call, rfl, rfl, rfl, ?_, ?_, rfl⟩
  swap
  · change 24 + (maskInput packet.bytes).bytes.size ≤ (wrapperOutputCapacity child).toNat
    rw [ready.capacity]
    change 24 + (maskInput packet.bytes).bytes.size ≤ 520
    omega
  change aes128Ctr (maskingKey node) call.counter (maskInput packet.bytes) call.capacity = _
  have capacity : call.capacity = 520 := by
    change (wrapperOutputCapacity child).toNat = 520
    rw [ready.capacity]
    rfl
  rw [counter, capacity]
  have fits : ¬ 520 < aes128CtrRequired (maskInput packet.bytes) := by
    change ¬ 520 < 24 + (maskInput packet.bytes).bytes.size
    omega
  simp [aes128Ctr, fits, maskOutput, unmasked]

theorem ctr_returns {base : Val} (call : WrapperInvocation base) (env : call.Environment) :
    ∃ out trace, CtrScheduledRun base call.authority env 0 call.cpu trace out ∧
      trace.length ≤ call.bound ∧ WrapperResult call out ∧
      ∀ e ∈ trace, CallAccess call.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  have complete : Crypto.HMACSHA256.BorrowedNative.Complete wrapperSpecification :=
    aes128_ctr.equal.referenceAndSafety
  obtain ⟨out, trace, run, budget, result, access⟩ := complete call env
  exact ⟨out, trace, run, budget, result,
    fun e h => access e h _ (List.mem_singleton_self _)⟩

theorem ctr_success_scheduled {base : Val} (c : WrapperInvocation base) (env : c.Environment)
    (room : aes128CtrRequired c.input ≤ c.capacity)
    (apart : ∀ (r : CtrRoutine) (i : Nat), i < Crypto.Keccak256.byteLength r.bytes →
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ≠ base + BitVec.ofNat 64 (r.offset + i)) :
    ∃ out, CtrScheduledRun base c.authority env 0 c.cpu (wrapperSuccessEvents c.cpu) out ∧
      (wrapperSuccessEvents c.cpu).length ≤ c.bound ∧ WrapperResult c out ∧
      ∀ e ∈ wrapperSuccessEvents c.cpu, CallAccess c.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, trace, run, budget, result, access⟩ := ctr_returns c env
  obtain ⟨other, canonical, _, otherResult, _⟩ := wrapper_scheduled c env
  let events := if c.capacity < aes128CtrRequired c.input then wrapperRejectEvents c.cpu
    else wrapperSuccessEvents c.cpu
  change CtrScheduledRun base c.authority env 0 c.cpu events other at canonical
  have traceEq := (Discv5.SendWhoareyou.X86_64.CtrScheduledRun.unique_until apart run canonical
    result.returns otherResult.returns).2
  have success : events = wrapperSuccessEvents c.cpu := if_neg (Nat.not_lt.mpr room)
  rw [traceEq, success] at run budget access
  exact ⟨out, run, budget, result, access⟩

end Discv5.PacketDecode.X86_64
