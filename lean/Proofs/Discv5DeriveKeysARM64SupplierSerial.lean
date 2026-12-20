import Proofs.Discv5DeriveKeysARM64Supplier
import Proofs.Discv5DeriveKeysOctets

namespace Discv5.DeriveKeys.Supplier.ARM64
open Arm64 (State)
open Crypto.Secp256k1.ECDH.ARM64
open Crypto.Secp256k1.ECDH (basePoint derive derive_eq)
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (callerLeave)

set_option maxRecDepth 30000
set_option maxHeartbeats 3600000
attribute [local irreducible] expected derive initialKey

/-- The enclosing caller owns the memory permissions. No restriction is
    imposed on readable or writable memory outside the ECDH subcall. -/
structure Nested (base : BitVec 64) (s : State) : Prop where
  entry : Initial base s
  loader : LiftRequirements base s
  literals : TableValues base s
  placement : Placement base s

structure Returned (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  registers : ∀ j : Fin 12, t.readReg64 (savedRegister j.val) = s.readReg64 (savedRegister j.val)
  live : t.status = .Running
  status : t.readReg64 .x0 = statusCode (expected s)
  data : OutputMatches s t
  frame : ∀ p, ¬(Crypto.Secp256k1.ECDH.ARM64.frame s).Contains p →
    (statusCode (expected s) = 0 → ¬(Crypto.Secp256k1.ECDH.ARM64.output s).Contains p) →
    t.mem.cells p = s.mem.cells p

def limit := Crypto.Secp256k1.LiftX.ARM64.stepBound + 4581600

variable {base : BitVec 64} {s t : State}

private theorem badPeer (c : Initial base s) (r : PeerRejected s t)
    (ref : expected s = .invalidPeer) : Returned s t := by
  refine ⟨r.pc,r.stack,r.saved,r.live,?_,?_,fun p h _ => r.outside p h⟩
  · rw [ref]; exact r.status
  · unfold OutputMatches
    rw [ref]
    exact fun p hit => r.outside p (fun h => c.frameOutput p ⟨h,hit⟩)

private theorem badScalar (c : Initial base s) (r : Rejected s t)
    (ref : expected s = .invalidScalar) : Returned s t := by
  refine ⟨r.pc,r.stack,r.saved,r.live,?_,?_,fun p h _ => r.outside p h⟩
  · rw [ref]; exact r.status
  · unfold OutputMatches
    rw [ref]
    exact fun p hit => r.outside p (fun h => c.frameOutput p ⟨h,hit⟩)

private theorem accepted {data : Vector UInt8 33} (r : Accepted s t data)
    (ref : expected s = .shared data) : Returned s t := by
  refine ⟨r.pc,r.stack,r.saved,r.live,?_,?_,?_⟩
  · rw [ref]; exact r.status
  · unfold OutputMatches
    rw [ref]
    exact r.output
  · intro p outside excluded
    exact r.outside p outside (excluded (by rw [ref];rfl))

theorem Nested.serial (c : Nested base s) :
    ∃ out events, LinkedExecution (imagesAt base) s events out ∧ Returned s out ∧ events.length ≤ limit := by
  obtain ⟨u,events,run,ready,count⟩ := validated c.entry c.placement c.loader
  cases peer : basePoint (initialKey s) with
  | none =>
    obtain ⟨path,r⟩ := peer_rejected c.entry run ready peer
    have ref : expected s = .invalidPeer := by rw [expected,derive_eq,peer]
    refine ⟨_,_,path,badPeer c.entry r ref,?_⟩
    · rw [List.length_append,decodedEvents_length,limit]
      change events.length + 8 ≤ _
      omega
  | some q =>
    letI : Prefix s := completePrefix s u events q
    have entry : Entry base s := peer_accepted c.entry run ready count peer
    cases decision : valid (inputValue s) with
    | false =>
      obtain ⟨path,r⟩ := rejected_replay entry decision
      have ref : expected s = .invalidScalar := by simp [expected,derive_eq,peer,decision]
      refine ⟨_,_,path,badScalar c.entry r ref,?_⟩
      · simp only [limit,List.length_append,decodedEvents_length]
        change (prefixEvents s).length + 13 + 8 ≤ _
        have := entry.count
        omega
    | true =>
      obtain ⟨out,trace,data,path,r,ref,bound⟩ := accepted_replay entry c.literals c.placement decision
      have ref : expected s = .shared data := by rw [expected];exact ref
      exact ⟨out,trace,path,accepted r ref,bound⟩

private theorem as_bytes (m : Arm64.Memory) (ptr : BitVec 64) (data : Vector UInt8 33)
    (read : ∀ j : Fin 33, m.read8 (ptr + BitVec.ofNat 64 j.val) = (data.get j).toBitVec) :
    secretAt m ptr = ⟨data.toArray⟩ := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [secretAt,AES128GHASH.RV64.octets,List.toList_toArray]
  apply List.ext_getElem
  · simp
  · intro j hj _
    have small : j < 33 := by simpa using hj
    rw [List.getElem_map,List.getElem_range,read ⟨j,small⟩,Array.getElem_toList]
    rfl

theorem Returned.agrees {i : Input} (r : Returned s t)
    (pk : initialKey s = i.publicKey) (sk : inputValue s = i.scalar) :
    t.readReg64 .x0 = BitVec.ofNat 64 (ecdhStatus i) ∧
    sharedPoint i = (if ecdhStatus i = 0 then some (secretAt t.mem (s.readReg64 .x2)) else none) ∧
    ∀ p, ¬(Crypto.Secp256k1.ECDH.ARM64.frame s).Contains p →
      (ecdhStatus i = 0 → ¬(Crypto.Secp256k1.ECDH.ARM64.output s).Contains p) →
      t.mem.cells p = s.mem.cells p := by
  have h : expected s = Crypto.Secp256k1.ECDH.reference i.publicKey i.privateKey := by
    rw [expected,pk,sk,Crypto.Secp256k1.ECDH.reference,EthLib.Base.ByteOrder.ofBE_eq_foldl]
    rfl
  have ac := supplier_ecdh i
  rw [← h] at ac
  have eq : statusCode (expected s) = BitVec.ofNat 64 (ecdhStatus i) := by
    rw [← ac.status_eq]
    cases expected s <;> rfl
  refine ⟨r.status.trans eq,?_,fun p h k => r.frame p h (fun z => k ?_)⟩
  · rw [ac.agrees.1,← ac.status_eq]
    have result := r.data
    unfold OutputMatches at result
    cases e : expected s with
    | invalidPeer | invalidScalar => rfl
    | shared data =>
      rw [e] at result
      rw [as_bytes _ _ data result]
      rfl
  · rw [← ac.status_eq]
    cases e : expected s <;> rw [e] at z <;> first | rfl | contradiction

end Discv5.DeriveKeys.Supplier.ARM64
