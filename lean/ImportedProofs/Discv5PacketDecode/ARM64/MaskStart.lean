import ImportedProofs.Discv5PacketDecode.ARM64.Length

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def loadOffset : Instr := .ldr .W64 .X64 false .x22 (.Offset .x19 8#64)
private def payloadAddress : Instr := .addSubShift .W64 .ADD .x22 .x19 .x22 .LSL 0
private def loadIv : Instr := .ldp .W64 false .x9 .x10 (.Offset .x22 0#64)
private def storeIv : Instr := .stp .W64 .x9 .x10 (.Offset .x21 0#64)

def ivOps : List Instr := [loadOffset, payloadAddress, loadIv, storeIv]

theorem iv_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 68 ivOps = true := rfl

def packetPointer (s : State) : Addr := s.readReg64 .x19 + s.mem.read64 (s.readReg64 .x19 + 8#64)

def ivStaged (s : State) : State :=
  let ptr := packetPointer s
  let lo := s.mem.read64 ptr
  let hi := s.mem.read64 (ptr + 8#64)
  let dst := s.readReg64 .x21
  let t := ((s.writeReg64 .x22 ptr).writeReg64 .x9 lo).writeReg64 .x10 hi
  (t.setMem ((s.mem.write64 dst lo).write64 (dst + 8#64) hi)).setPC (s.pc + 16#64)

def ivTrace (pc sp descriptor payload header : Addr) : List InstructionObservation :=
  [sequential pc sp [⟨false, descriptor + 8#64, 8⟩],
   sequential (pc + 4#64) sp,
   sequential (pc + 8#64) sp [⟨false, payload, 8⟩, ⟨false, payload + 8#64, 8⟩],
   sequential (pc + 12#64) sp [⟨true, header, 8⟩, ⟨true, header + 8#64, 8⟩]]

set_option linter.unusedSimpArgs false in
theorem iv_effects (s : State) (offset : s.mem.canRead (s.readReg64 .x19 + 8#64) 8 = true)
    (src : s.mem.canRead (packetPointer s) 8 = true)
    (srcTail : s.mem.canRead (packetPointer s + 8#64) 8 = true)
    (dst : s.mem.canWrite (s.readReg64 .x21) 8 = true)
    (dstTail : s.mem.canWrite (s.readReg64 .x21 + 8#64) 8 = true) :
    runDecoded ivOps s = ivStaged s ∧
      decodedEvents ivOps s = ivTrace s.pc s.sp (s.readReg64 .x19) (packetPointer s) (s.readReg64 .x21) := by
  let loaded := (s.writeReg64 .x22 (s.mem.read64 (s.readReg64 .x19 + 8#64))).advancePC
  let pointed := ((s.writeReg64 .x22 (packetPointer s)).setPC (s.pc + 8#64))
  let bytes := ((pointed.writeReg64 .x9 (s.mem.read64 (packetPointer s))).writeReg64 .x10
    (s.mem.read64 (packetPointer s + 8#64))).advancePC
  have first : execute loadOffset s = loaded :=
    Discv5.Action.ARM64.load_gpr 0#64 s 22 19 8#64 offset
  have second : execute payloadAddress loaded = pointed := by
    have effect := Discv5.Action.ARM64.add_gpr 0#64 loaded .x22 .x19 .x22
    change execute payloadAddress loaded =
      (loaded.writeReg64 .x22 (loaded.readReg64 .x19 + loaded.readReg64 .x22)).advancePC at effect
    rw [effect]
    simp [loaded, pointed, packetPointer, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc]
    funext i; by_cases h : i = 22#5 <;> simp [h]
  have third : execute loadIv pointed = bytes := by
    have base : pointed.readReg64 .x22 = packetPointer s := by
      simp [pointed, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    change (if !(pointed.mem.canRead (pointed.readReg64 .x22 + 0#64) 8 &&
        pointed.mem.canRead (pointed.readReg64 .x22 + 0#64 + 8#64) 8) then _ else _) = _
    rw [BitVec.add_zero, base]
    change (if !(s.mem.canRead (packetPointer s) 8 && s.mem.canRead (packetPointer s + 8#64) 8)
      then _ else _) = _
    rw [src, srcTail]
    rfl
  have fourth : execute storeIv bytes = ivStaged s := by
    have base : bytes.readReg64 .x21 = s.readReg64 .x21 := by
      simp [bytes, pointed, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write]
    change (if !(bytes.mem.canWrite (bytes.readReg64 .x21 + 0#64) 8 &&
        bytes.mem.canWrite (bytes.readReg64 .x21 + 0#64 + 8#64) 8) then _ else _) = _
    rw [BitVec.add_zero, base]
    change (if !(s.mem.canWrite (s.readReg64 .x21) 8 && s.mem.canWrite (s.readReg64 .x21 + 8#64) 8)
      then _ else _) = _
    rw [dst, dstTail]
    simp [bytes, pointed, ivStaged, State.advancePC, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc, base]
    rfl
  constructor
  · change execute storeIv (execute loadIv (execute payloadAddress (execute loadOffset s))) = _
    rw [first, second, third, fourth]
  · simp only [ivOps, decodedEvents, instructionObservation,
      show execInstWithSvc noSyscalls = execute from rfl, first, second, third, fourth]
    simp [ivTrace, sequential, dataAccesses, loadOffset, payloadAddress, loadIv, storeIv,
      evalAddrMode, MemWidth.bytes, loaded, pointed, bytes, ivStaged, State.setMem,
      State.advancePC, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
      BitVec.add_assoc]

theorem iv_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 68#64) (loaded : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (offset : s.mem.canRead (s.readReg64 .x19 + 8#64) 8 = true)
    (src : s.mem.canRead (packetPointer s) 8 = true)
    (srcTail : s.mem.canRead (packetPointer s + 8#64) 8 = true)
    (dst : s.mem.canWrite (s.readReg64 .x21) 8 = true)
    (dstTail : s.mem.canWrite (s.readReg64 .x21 + 8#64) 8 = true) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s (decodedEvents ivOps s) (ivStaged s) := by
  have computed := (iv_effects s offset src srcTail dst dstTail).1
  have done : (runDecoded ivOps s).status = .Running := by rw [computed]; exact live
  have run := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (iv_checked calls) pc loaded done
  rwa [computed] at run

def countOps : List Instr :=
  [.addSubImm .W64 .SUB .x9 .x23 16 false, .moveWide .W64 .MOVZ .x10 496 0,
    .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0, .condSelect .W64 .CSEL .x9 .x9 .x10 .CC]

def selectedCount (s : State) : Addr :=
  let rem := s.readReg64 .x23 - 16#64
  if rem.toNat < 496 then rem else 496#64

def counted (s : State) : State :=
  let rem := s.readReg64 .x23 - 16#64
  let t := (s.writeReg64 .x9 (selectedCount s)).writeReg64 .x10 496#64
  (t.setPState (compareFlags rem 496#64)).setPC (s.pc + 16#64)

theorem count_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 84 countOps = true := rfl

theorem selected_length (s : State) (packet : ByteArray)
    (enough : 16 ≤ packet.size) (size : (s.readReg64 .x23).toNat = packet.size) :
    (selectedCount s).toNat = (masked packet).length := by
  have rem : (s.readReg64 .x23 - 16#64).toNat = packet.size - 16 := by
    rw [BitVec.toNat_sub_of_le (by change 16 ≤ (s.readReg64 .x23).toNat; omega), size]
    rfl
  simp only [selectedCount, rem, masked_length]
  split
  · omega
  · change 496 = _; omega

set_option linter.unusedSimpArgs false in
theorem count_effects (s : State) :
    runDecoded countOps s = counted s ∧ decodedEvents countOps s =
      [sequential s.pc s.sp, sequential (s.pc + 4#64) s.sp,
        sequential (s.pc + 8#64) s.sp, sequential (s.pc + 12#64) s.sp] := by
  let rem := s.readReg64 .x23 - 16#64
  let t := (s.writeReg64 .x9 rem).advancePC
  let u := (t.writeReg64 .x10 496#64).advancePC
  let v := (u.setPState (compareFlags rem 496#64)).advancePC
  have first : execute countOps[0]! s = t := Discv5.Action.ARM64.sub_imm 0#64 s .x9 .x23 16
  have second : execute countOps[1]! t = u := rfl
  have third : execute countOps[2]! u = v := by
    have effect := Discv5.Action.ARM64.compare_gpr 0#64 u .x9 .x10
    change execute countOps[2]! u =
      (u.setPState (compareFlags (u.readReg64 .x9) (u.readReg64 .x10))).advancePC at effect
    rw [effect]
    simp [u, t, v, State.advancePC, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  have fourth : execute countOps[3]! v = counted s := by
    have carry : v.pstate.c = decide (496 ≤ rem.toNat) := compare_carry _ _
    change (v.writeReg64 .x9 (if !v.pstate.c then v.readReg64 .x9 else v.readReg64 .x10)).advancePC = _
    rw [carry]
    by_cases lt : rem.toNat < 496 <;>
      simp [lt, show 496 ≤ rem.toNat ↔ ¬ rem.toNat < 496 by omega, v, u, t, counted, selectedCount, rem,
        State.advancePC, State.setPC, State.setPState, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, BitVec.add_assoc] <;>
      funext i <;> by_cases h9 : i = 9#5 <;> by_cases h10 : i = 10#5 <;> simp_all
  constructor
  · change execute countOps[3]! (execute countOps[2]! (execute countOps[1]! (execute countOps[0]! s))) = _
    rw [first, second, third, fourth]
  · change [instructionObservation countOps[0]! s, instructionObservation countOps[1]! (execute countOps[0]! s),
      instructionObservation countOps[2]! (execute countOps[1]! (execute countOps[0]! s)),
      instructionObservation countOps[3]! (execute countOps[2]! (execute countOps[1]! (execute countOps[0]! s)))] = _
    unfold instructionObservation
    simp only [show execInstWithSvc noSyscalls = execute from rfl, first, second, third, fourth]
    simp [countOps, dataAccesses, sequential, t, u, v, counted, State.advancePC, State.setPState, State.setPC,
      State.writeReg64, BitVec.add_assoc]

theorem count_effect (s : State) : runDecoded countOps s = counted s :=
  (count_effects s).1

end Discv5.PacketDecode.ARM64
