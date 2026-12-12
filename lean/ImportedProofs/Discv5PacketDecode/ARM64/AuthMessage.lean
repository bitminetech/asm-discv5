import ImportedProofs.Discv5PacketDecode.ARM64.AuthCopy

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Poly1305.ARM64 (decodeAt)
open Discv5.Copy.ARM64 (kept)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

theorem jump_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {off : Nat} {delta : Addr} (pc : s.pc = base + BitVec.ofNat 64 off) (fit : off < 2^64)
    (decoded : decodeAt (fun addr => program addr calls) off = some (.b delta))
    (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s [instructionObservation (.b delta) s]
      (s.setPC (s.pc + delta)) := by
  exact one_step pc fit decoded code (.localStep (by rfl)) live live

private theorem message_call_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 428 = decode calls.copyMessageId := by
  change decode (calls.copyMessageId.extractLsb' 24 8 ++ calls.copyMessageId.extractLsb' 16 8 ++
    calls.copyMessageId.extractLsb' 8 8 ++ calls.copyMessageId.extractLsb' 0 8) = decode calls.copyMessageId
  rw [unpack_word]

def authMessageTrace (base sp copy input header : Addr) : List InstructionObservation :=
  fixedAuthCopyTrace (base + 416#64) sp copy input (header + 40#64) 32 ++
    [⟨base + 432#64, base + 608#64, sp, sp, []⟩]

theorem Entry.auth_message {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {trace : List InstructionObservation} {data : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + 416#64) (live : t.status = .Running) (stack : t.sp = localBase s)
    (header : t.readReg64 .x21 = s.readReg64 .x2)
    (source : t.readReg64 .x24 = (stackBuffer s).base + 1991#64) (dataLen : data.length = 32)
    (plain : Bytes t.mem (t.readReg64 .x24) data) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 169 ∧ out.pc = base + 608#64 ∧ out.status = .Running ∧ out.sp = localBase s ∧
      Bytes out.mem (s.readReg64 .x2 + 40#64) data ∧
      (∀ p, ¬(regionSlice (headerBuffer s) 40 32).Contains p → out.mem.cells p = t.mem.cells p) ∧
      events = authMessageTrace base (localBase s) copy ((stackBuffer s).base + 1991#64) (s.readReg64 .x2) := by
  have reads : Bytes t.mem (regionSlice (stackBuffer s) 1991 32).base data := by rw [source] at plain; exact plain
  have decoded := (message_call_decoded calls).trans entry.relocations.copyMessageId
  have cont : decodeAt (fun addr => program addr calls) 432 = some (.b 176#64) := rfl
  obtain ⟨u, before, body, cost, copied, copyTrace⟩ := entry.fixed_auth_copy placed run pc (by decide) 40 0 32
    (by rfl) decoded cont live stack header source (by decide) (by decide)
  have atJump : u.pc = base + 432#64 := copied.returned_from_fixed pc
  have jump := jump_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) atJump (by decide) cont
    ((run.append body).keeps_code entry.wrapperImage) copied.live
  have next : (u.setPC (u.pc + 176#64)).pc = base + 608#64 := by
    change u.pc + 176#64 = _
    rw [atJump, BitVec.add_assoc]
    rfl
  have sp := congrArg State.sp copied.preserved
  refine ⟨_, _, body.append jump, ?_, next, copied.live, sp.trans stack, copied.bytes reads dataLen.symm,
    copied.frame, ?_⟩
  · rw [List.length_append]
    change before.length + 1 ≤ 169
    change before.length ≤ 168 at cost
    omega
  · unfold authMessageTrace instructionObservation
    rw [copyTrace, pc, stack]
    have flow : (u.pc + 176#64) = base + 608#64 := next
    have uSP : u.sp = localBase s := sp.trans stack
    change _ ++ [(⟨u.pc, u.pc + 176#64, u.sp, u.sp, []⟩ : InstructionObservation)] = _
    rw [flow, atJump, uSP]
    rfl

end Discv5.PacketDecode.ARM64
