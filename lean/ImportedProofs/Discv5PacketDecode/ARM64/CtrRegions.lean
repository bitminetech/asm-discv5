import ImportedProofs.Discv5PacketDecode.ARM64.PrepareCtr

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked Crypto.AES128CTR.ARM64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_aligned)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem CtrArguments.childStack {base : Addr} {s v : State} {packet : ByteList} (args : CtrArguments base s v packet) :
    wrapperStackRegion v = regionSlice (stackBuffer s) 0 1424 := by
  unfold wrapperStackRegion stackBuffer regionSlice stackRegion
  congr 1
  rw [args.stack, localBase, BitVec.sub_sub]
  simp

theorem CtrArguments.childInput {base : Addr} {s v : State} {packet : ByteList} (args : CtrArguments base s v packet) :
    wrapperInputRegion v 520 = regionSlice (stackBuffer s) 1424 520 := by
  unfold wrapperInputRegion regionSlice
  rw [args.input, local_base_eq]

theorem CtrArguments.childOutput {base : Addr} {s v : State} {packet : ByteList} (args : CtrArguments base s v packet) :
    wrapperOutputRegion v 520 = regionSlice (stackBuffer s) 1944 520 := by
  unfold wrapperOutputRegion regionSlice
  rw [args.output, local_base_eq, BitVec.add_assoc]
  rfl

theorem CtrArguments.childKey {base : Addr} {s v : State} {packet : ByteList} (args : CtrArguments base s v packet) :
    wrapperKeyRegion v = regionSlice (nodeIdBuffer s) 0 16 := by
  unfold wrapperKeyRegion regionSlice
  rw [args.key]
  simp [nodeIdBuffer]

theorem CtrArguments.childCounter {base : Addr} {s v : State} {packet : ByteList} (args : CtrArguments base s v packet) :
    wrapperCounterRegion v = regionSlice (headerBuffer s) 0 16 := by
  unfold wrapperCounterRegion regionSlice
  rw [args.counter]
  simp [headerBuffer]

theorem Entry.ctr_regions {base copy ctr loadBE : Addr} {calls : CallWords} {s v : State}
    {packet : ByteList} {nodeId : NodeId} {events : List InstructionObservation}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s events v) (args : CtrArguments base s v packet)
    (encoded : EncodedByteList v.mem (v.readReg64 .x2) (maskInputList packet.bytes))
    (cap : outputCapacity v = 520#64) (read : ∀ p n, s.mem.canRead p n = true → v.mem.canRead p n = true) :
    WrapperSuccessRegions v 520 520 := by
  let stack := (stackBuffer s)
  let key := (nodeIdBuffer s)
  let header := (headerBuffer s)
  have sf := entry.stackAccess
  have hf := entry.headerAccess
  have kf := entry.nodeIdAccess
  have write (p : Addr) (h : s.mem.canWrite p 1 = true) : v.mem.canWrite p 1 = true := by
    simpa only [Memory.canWrite, Memory.allPerm, run.keeps_permissions] using h
  have stackKey (off n : Nat) (fit : off + n ≤ 2560) :
      (regionSlice stack off n).Disjoint (regionSlice key 0 16) := by
    intro p both
    have inside := regionSlice_inside stack off n sf.valid (by exact fit) p both.1
    have keyInside := regionSlice_inside key 0 16 kf.valid (by change 16 ≤ 32; decide) p both.2
    exact entry.exclusive p (.inr inside) (.inr (.inl keyInside))
  have stackIv (off n : Nat) (fit : off + n ≤ 2560) :
      (regionSlice stack off n).Disjoint (regionSlice header 0 16) := by
    intro p both
    have inside := regionSlice_inside stack off n sf.valid (by exact fit) p both.1
    have ivInside := regionSlice_inside header 0 16 hf.valid (by change 16 ≤ 1064; decide) p both.2
    exact entry.headerStack p ⟨ivInside, inside⟩
  have payloadOffset : wrapperPayloadOffset v = 24#64 := encoded.offset
  have inputCnt : inputCount v = BitVec.ofNat 64 (maskInputList packet.bytes).bytes.size := encoded.count
  have countBound : (maskInputList packet.bytes).bytes.size ≤ 496 := (mask_input_wf packet.bytes).2.2.2
  have countSmall : (maskInputList packet.bytes).bytes.size < 2^64 := by omega
  have available : 1424 ≤ v.sp.toNat := by
    rw [args.stack, localBase, BitVec.toNat_sub_of_le
      (by change 1136 ≤ s.sp.toNat; have := entry.stackAvailable; omega)]
    change 1424 ≤ s.sp.toNat - 1136
    have := entry.stackAvailable
    omega
  have aligned : v.sp.toNat % 16 = 0 := by
    rw [args.stack]
    exact stackRegion_aligned _ 1136 entry.stackAligned (by decide) (by have := entry.stackAvailable; omega)
  have inputValid := (sf.toReadable.slice 1424 520 (by change 1424 + 520 ≤ 2560; decide)).valid
  have outValid := (sf.toReadable.slice 1944 520 (by change 1944 + 520 ≤ 2560; decide)).valid
  have keyValid := (kf.slice 0 16 (by change 16 ≤ 32; decide)).valid
  have counterValid := (hf.toReadable.slice 0 16 (by change 16 ≤ 1064; decide)).valid
  refine ⟨available, aligned, args.childInput ▸ inputValid, args.childOutput ▸ outValid,
    args.childKey ▸ keyValid, args.childCounter ▸ counterValid, by rw [payloadOffset]; decide, ?_,
    by rw [cap]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [payloadOffset, inputCnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt countSmall]
    change 24 + (maskInputList packet.bytes).bytes.size ≤ 520
    omega
  · rw [args.childStack, args.childInput]
    exact regionSlices_disjoint stack 0 1424 1424 520 sf.valid (by decide)
      (by change 1424 + 520 ≤ 2560; decide)
  · rw [args.childStack, args.childOutput]
    exact regionSlices_disjoint stack 0 1424 1944 520 sf.valid (by decide)
      (by change 1944 + 520 ≤ 2560; decide)
  · rw [args.childStack, args.childKey]
    exact stackKey 0 1424 (by decide)
  · rw [args.childStack, args.childCounter]
    exact stackIv 0 1424 (by decide)
  · rw [args.childOutput, args.childInput]
    intro p h
    exact regionSlices_disjoint stack 1424 520 1944 520 sf.valid (by decide)
      (by change 1944 + 520 ≤ 2560; decide) p h.symm
  · rw [args.childOutput, args.childCounter]
    exact stackIv 1944 520 (by decide)
  · rw [args.childOutput, args.childKey]
    exact stackKey 1944 520 (by decide)
  · rw [args.childStack]
    exact fun p h => read p 1 ((sf.toReadable.slice 0 1424 (by change 1424 ≤ 2560; decide)).bytes p h)
  · rw [args.childStack]
    exact fun p h => write p ((sf.slice 0 1424 (by change 1424 ≤ 2560; decide)).writes p h)
  · rw [args.childKey]
    exact fun p h => read p 1 ((kf.slice 0 16 (by change 16 ≤ 32; decide)).bytes p h)
  · rw [args.childCounter]
    exact fun p h => read p 1 ((hf.toReadable.slice 0 16 (by change 16 ≤ 1064; decide)).bytes p h)
  · rw [args.childInput]
    exact fun p h => read p 1 ((sf.toReadable.slice 1424 520 (by change 1424 + 520 ≤ 2560; decide)).bytes p h)
  · rw [args.childOutput]
    exact fun p h => read p 1 ((sf.toReadable.slice 1944 520 (by change 1944 + 520 ≤ 2560; decide)).bytes p h)
  · rw [args.childOutput]
    exact fun p h => write p ((sf.slice 1944 520 (by change 1944 + 520 ≤ 2560; decide)).writes p h)

end Discv5.PacketDecode.ARM64
