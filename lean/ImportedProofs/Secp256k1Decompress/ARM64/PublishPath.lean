import ImportedProofs.Secp256k1Decompress.ARM64.PublishedBytes
import ImportedProofs.Secp256k1Decompress.ARM64.AffineReturn

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canRead writeWords_canWrite)

structure PublicationAccess (s : State) : Prop where
  x : ReadBlock s.mem (s.sp + 96#64)
  y : ReadBlock s.mem (s.sp + 128#64)
  low : WriteBlock s.mem (s.readReg64 .x20)
  high : WriteBlock s.mem (s.readReg64 .x20 + 32#64)

structure Publication (s t : State) : Prop where
  pc : t.pc = s.pc + 80#64
  stack : t.sp = s.sp
  live : t.status = s.status
  returnedStatus : t.readReg64 .x0 = 0#64
  memory : t.mem =
    let low := writeLimbs s.mem (s.readReg64 .x20) (reversed (readLimbs s.mem (s.sp + 96#64)))
    writeLimbs low (s.readReg64 .x20 + 32#64) (reversed (readLimbs low (s.sp + 128#64)))

private theorem publish_status (s : State) :
    let t := execute (movz .x0 0) s
    t.pc = s.pc + 4#64 ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.readReg64 .x0 = 0#64 ∧ t.mem = s.mem := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem publication (s : State) (access : PublicationAccess s) :
    Publication s (runDecoded publish s) := by
  have before := publish_coordinate .x s access.x
    (by rw [show Coordinate.x.offset = 0#64 from rfl, BitVec.add_zero]; exact access.low)
  let x := runDecoded Coordinate.x.code s
  have read p (h : s.mem.canRead p 8 = true) : x.mem.canRead p 8 = true := by
    rw [show x.mem = _ from before.memory]
    exact writeWords_canRead _ _ _ _ _ _ h
  have write p (h : s.mem.canWrite p 8 = true) : x.mem.canWrite p 8 = true := by
    rw [show x.mem = _ from before.memory]
    exact (writeWords_canWrite _ _ _ _ _ _).trans h
  have y : ReadBlock x.mem (x.sp + BitVec.ofNat 64 Coordinate.y.localOffset) := by
    rw [show x.sp = s.sp from before.stack]
    exact ⟨read _ access.y.first, read _ access.y.second, read _ access.y.third, read _ access.y.fourth⟩
  have high : WriteBlock x.mem (x.readReg64 .x20 + Coordinate.y.offset) := by
    rw [show x.readReg64 .x20 = s.readReg64 .x20 from before.destination]
    exact ⟨write _ access.high.first, write _ access.high.second, write _ access.high.third,
      write _ access.high.fourth⟩
  have after := publish_coordinate .y x y high
  obtain ⟨pc, sp, live, status, mem⟩ := publish_status (runDecoded Coordinate.y.code x)
  rw [publish_pieces, run_append, run_append]
  refine ⟨pc.trans ?_, sp.trans (after.stack.trans before.stack),
    live.trans (after.live.trans before.live), status, mem.trans ?_⟩
  · rw [after.pc, show x.pc = _ from before.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [after.memory, show x.mem = _ from before.memory, show x.sp = _ from before.stack,
      show x.readReg64 .x20 = _ from before.destination]
    simp only [show Coordinate.x.offset = 0#64 from rfl, BitVec.add_zero,
      show Coordinate.y.offset = 32#64 from rfl, Coordinate.localOffset]

theorem publication_replay {base : BitVec 64} {s : State} (pc : s.pc = base + 0x44#64)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (access : PublicationAccess s) :
    LinkedExecution (images base) s (decodedEvents publish s) (runDecoded publish s) :=
  fragment publish_checked pc loaded ((publication s access).live.trans live)

end Discv5.Imported.Secp256k1Decompress.ARM64
