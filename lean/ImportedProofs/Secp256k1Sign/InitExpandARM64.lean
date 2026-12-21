import ImportedProofs.Secp256k1Sign.InitEncoded
import ImportedProofs.Secp256k1Decompress.ARM64.Baseline

namespace Discv5.Init.ARM64.Expand

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.Imported
open Secp256k1Decompress.ARM64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 25000
set_option maxHeartbeats 1900000

structure Input (s : State) (d : Fn) (scope : BorrowScope) : Prop where
  key : Encoded s.mem (s.readReg64 .x0) d
  entry : Entry s
  rights : ScopedPermissions scope s.mem
  power : (readLimbs s.mem (s.pc + 0x1b48#64)).value = Secp256k1PointAffine.inverseExponent
  returnSite : ∀ r, (images s.pc r).fetch (s.readReg64 .lr) = none

structure Together (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  source : s.readReg64 .x0 = t.readReg64 .x0
  destination : s.readReg64 .x1 = t.readReg64 .x1
  back : s.readReg64 .lr = t.readReg64 .lr

structure Return (s t : State) (d : Fn) (scope : BorrowScope) (tr : List InstructionObservation) : Prop where
  run : LinkedExecution (images s.pc) s tr t
  post : SerialResult s t
  first : ∀ event ∈ tr, event.pc ≠ s.readReg64 .lr
  access : ∀ e ∈ tr, CallAccess scope (observedAccessEvent e)
  trace : hasSerialTrace s t tr
  bound : tr.length ≤ 236715
  ok : t.readReg64 .x0 = 0
  bytes : outputAt s t = rawPoint d

variable {s t : State} {d e : Fn} {a b : Config} {p q : BorrowScope}

theorem Input.run (h : Input s d p) (valid : a.scalar = some d) :
    ∃ tr out, Return s out d p tr := by
  obtain ⟨tr,out,run,bound,post,seen,first⟩ :=
    h.entry.serial_first_return h.power h.returnSite
  have ans : Secp256k1Decompress.reference (inputTag s) (inputX s) = some (rawPoint d) := by
    rw [show inputTag s = tag d from h.key.values.1, show inputX s = xCoord d from h.key.values.2.1]
    exact (identity valid).1
  have ok := post.returnedStatus
  have data := post.result
  rw [ans] at ok data
  exact ⟨tr,out,run,post,first,run.borrowed_accesses h.rights,seen,bound,ok,data⟩

theorem pair (h : Input s d p) (k : Input t e q) (pub : Public a b)
    (l : a.scalar = some d) (r : b.scalar = some e) (cpu : Together s t) :
    ∃ tr u v, Return s u d p tr ∧ Return t v e q tr := by
  obtain ⟨tagEq,xEq,_⟩ := pub.same_point l r
  have same : WrapperPublic s t := ⟨cpu.pc,cpu.stack,cpu.source,cpu.destination,cpu.back,
    h.key.values.1.trans (tagEq.trans k.key.values.1.symm),
    h.key.values.2.1.trans (xEq.trans k.key.values.2.1.symm)⟩
  obtain ⟨events,u,f⟩ := h.run l
  obtain ⟨other,v,g⟩ := k.run r
  have trace := same.serial_trace h.entry k.entry f.trace g.trace f.post.continuation g.post.continuation
  exact ⟨events,u,v,f,trace.symm ▸ g⟩

end Discv5.Init.ARM64.Expand
