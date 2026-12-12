import ImportedProofs.Discv5PacketDecode.ARM64.Descriptors
import ImportedProofs.Discv5PacketDecode.ARM64.MaskView

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.AES128CTR.ARM64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

structure CtrArguments (base : Addr) (s v : State) (packet : ByteList) : Prop where
  key : v.readReg64 .x0 = s.readReg64 .x1
  counter : v.readReg64 .x1 = s.readReg64 .x2
  input : v.readReg64 .x2 = localBase s
  output : v.readReg64 .x3 = localBase s + 520#64
  stack : v.sp = localBase s
  returnPC : v.readReg64 .lr = base + 176#64
  live : v.status = .Running
  savedHeader : v.readReg64 .x21 = s.readReg64 .x2
  total : v.readReg64 .x23 = BitVec.ofNat 64 packet.bytes.size

private theorem kept_gpr {s t : State} (same : Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept s)
    (r : BitVec 5) (privateReg : ¬ (r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5)) :
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have value := congrArg (fun v : State => v.regs.read r) same
  by_cases zr : r = 31#5
  · simp [State.readReg64, zr]
  · simpa [Discv5.Copy.ARM64.kept, State.readReg64, RegFile.read, privateReg, zr] using value

private theorem called_regs (s : State) (packet : ByteList) (copy : Addr) :
    let u := called (maskCopyState s packet) copy
    u.readReg64 .x20 = s.readReg64 .x1 ∧ u.readReg64 .x21 = s.readReg64 .x2 ∧
      u.readReg64 .x23 = BitVec.ofNat 64 packet.bytes.size := by
  have original := afterLength_regs s packet
  refine ⟨?_, ?_, ?_⟩
  · change (afterLength s packet).readReg64 .x20 = _
    exact original.2.1
  · change (afterLength s packet).readReg64 .x21 = _
    exact original.2.2.1
  · change (afterLength s packet).readReg64 .x23 = _
    exact original.2.2.2

def ctrPrefixTrace (base copy ctr : Addr) (s : State) (packet : ByteList) : List InstructionObservation :=
  let stack := localBase s
  throughMaskedCopyTrace base copy s packet ++
    [sequential (base + 156#64) stack, sequential (base + 160#64) stack,
     sequential (base + 164#64) stack, sequential (base + 168#64) stack,
     ⟨base + 172#64, ctr, stack, stack, []⟩]

theorem Entry.prepare_ctr {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (size : wellSized packet) (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base)) :
    ∃ v events, LinkedExecution (imageAt base copy ctr loadBE calls) s events v ∧
      events.length ≤ 48 + 5 * (masked packet.bytes).length ∧ v.pc = ctr ∧ CtrArguments base s v packet ∧
      EncodedByteList v.mem (v.readReg64 .x2) (maskInputList packet.bytes) ∧ outputCapacity v = 520#64 ∧
      (∀ p, ¬(maskedTarget s packet).Contains p → v.mem.cells p = (maskMemory s packet).cells p) ∧
      (∀ p n, s.mem.canRead p n = true → v.mem.canRead p n = true) ∧
      events = ctrPrefixTrace base copy ctr s packet := by
  let u := called (maskCopyState s packet) copy
  obtain ⟨copied, prior, _, ran, _, budget, resume, live, regs, bytes, _, frame, canRead, exactHead⟩ :=
    entry.mask_copy_execute size placed
  let args := ctrArgs copied
  let v := called args ctr
  have argsRun := ctrArgs_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    resume (ran.keeps_code entry.wrapperImage) live
  have argsPC : args.pc = base + 172#64 := by
    change copied.pc + 16#64 = _
    rw [resume, BitVec.add_assoc]
    rfl
  have call := call_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) argsPC (by decide)
    ((ctr_decoded calls).trans entry.relocations.ctr) (argsRun.keeps_code (ran.keeps_code entry.wrapperImage))
    (show args.status = .Running from live)
  have sp : copied.sp = localBase s := by
    have same := congrArg State.sp regs
    change copied.sp = u.sp at same
    have stack := (entry.mask_copy_ready size)
    obtain ⟨_, _, _, _, _, _, _, _, initialStack, _, _⟩ := stack
    exact same.trans initialStack
  obtain ⟨key0, iv0, cnt0⟩ := called_regs s packet copy
  have key : copied.readReg64 .x20 = s.readReg64 .x1 := (kept_gpr regs 20#5 (by decide)).trans key0
  have iv : copied.readReg64 .x21 = s.readReg64 .x2 := (kept_gpr regs 21#5 (by decide)).trans iv0
  have lr : v.readReg64 .lr = base + 176#64 := by
    change args.pc + 4#64 = _
    rw [argsPC, BitVec.add_assoc]
    rfl
  have count : copied.readReg64 .x23 = BitVec.ofNat 64 packet.bytes.size :=
    (kept_gpr regs 23#5 (by decide)).trans cnt0
  have actual : CtrArguments base s v packet :=
    ⟨key, iv, sp, congrArg (· + 520#64) sp, sp, lr, live, iv, count⟩
  obtain ⟨cap, off, count, out⟩ := mask_copy_descriptors s copied packet frame
  have selectedEq : selectedSize s packet = BitVec.ofNat 64 (maskInputList packet.bytes).bytes.size := by
    obtain ⟨_, _, _, _, _, _, _, given, _, _, _⟩ := entry.mask_copy_ready size
    change (selectedSize s packet).toNat = (masked packet.bytes).length at given
    apply BitVec.eq_of_toNat_eq
    change (selectedSize s packet).toNat = (masked packet.bytes).toArray.size % 2^64
    rw [List.size_toArray, Nat.mod_eq_of_lt (by rw [masked_length]; have := Nat.min_le_left 496 (packet.bytes.size - 16); omega)]
    exact given
  have encoded : EncodedByteList v.mem (v.readReg64 .x2) (maskInputList packet.bytes) := by
    rw [actual.input]
    refine ⟨cap, off, count.trans selectedEq, ?_⟩
    intro i
    have inside : i.val < (masked packet.bytes).length := by
      simpa only [maskInputList, ByteArray.size, List.size_toArray] using i.isLt
    have value := bytes i.val inside
    change copied.mem.read8 ((maskedTarget s packet).base + BitVec.ofNat 64 i.val) = _ at value
    have location : (maskedTarget s packet).base = localBase s + 24#64 := by
      rw [local_base_eq, BitVec.add_assoc]
      rfl
    rw [location, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    have asArray : (maskInputList packet.bytes).bytes[i.val]! = (masked packet.bytes)[i.val] := by
      rw [getElem!_pos (maskInputList packet.bytes).bytes i.val i.isLt]
      exact List.getElem_toArray i.isLt
    rw [asArray]
    exact value
  have finalCap : outputCapacity v = 520#64 := by
    change copied.mem.read64 (v.readReg64 .x3) = _
    rw [actual.output]
    exact out
  refine ⟨v, _, (ran.append argsRun).append call, ?_, rfl, actual, encoded, finalCap, frame, canRead, ?_⟩
  · simp only [List.length_append]
    change prior.length + 4 + 1 ≤ _
    omega
  · unfold ctrPrefixTrace
    have argStack : args.sp = localBase s := sp
    rw [exactHead, ctrArgs_trace, resume, sp, Discv5.MessageDecrypt.ARM64.branch_trace, argsPC, argStack]
    simp [List.append_assoc, BitVec.add_assoc]

end Discv5.PacketDecode.ARM64
