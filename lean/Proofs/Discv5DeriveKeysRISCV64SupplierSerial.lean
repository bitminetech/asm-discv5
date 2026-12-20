import Proofs.Discv5DeriveKeysRISCV64Supplier
import Proofs.Discv5DeriveKeysOctets

namespace Discv5.DeriveKeys.Supplier.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Secp256k1.ECDH.RISCV64
open Crypto.Secp256k1.ECDH (basePoint derive derive_eq shared)
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Secp256k1.PointMul.RISCV64 (observations_length restoreCode)

set_option maxRecDepth 30000
set_option maxHeartbeats 3600000
attribute [local irreducible] nativeResult derive initialKey

structure Nested (base : Addr) (s : CPU) : Prop where
  entry : Initial base s
  loader : LiftRequirements base s
  padding : ∀ r : Crypto.Secp256k1.PointAffine.RISCV64.PowerImage,
    s.mem.canExec (codeRegion base (.affine (.leaf r))).base
      (codeRegion base (.affine (.leaf r))).bytes = true

structure Returned (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  registers : ∀ j : Fin 13, t.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register
  status : t.reg 10#5 = statusCode (nativeResult s)
  data : OutputMatches s t
  frame : ∀ p, ¬(Crypto.Secp256k1.ECDH.RISCV64.frame s).Contains p →
    (statusCode (nativeResult s) = 0 → ¬(Crypto.Secp256k1.ECDH.RISCV64.output s).Contains p) →
    t.mem.cells p = s.mem.cells p

variable {base : Addr} {s t : CPU}

private theorem badPeer (c : Initial base s) (r : PeerRejected s t)
    (ref : nativeResult s = .invalidPeer) : Returned s t := by
  refine ⟨r.pc,r.stack,r.savedRegs,?_,?_,fun p h _ => r.outside p h⟩
  · rw [ref]; exact r.status
  · unfold OutputMatches
    rw [ref]
    exact fun p hit => r.outside p (fun h => c.frameOutput p ⟨h,hit⟩)

private theorem badScalar (c : Initial base s) (r : Rejected s t)
    (ref : nativeResult s = .invalidScalar) : Returned s t := by
  refine ⟨r.pc,r.stack,r.savedRegs,?_,?_,fun p h _ => r.outside p h⟩
  · rw [ref]; exact r.status
  · unfold OutputMatches
    rw [ref]
    exact fun p hit => r.outside p (fun h => c.frameOutput p ⟨h,hit⟩)


private theorem accepted [Prefix s] (r : Accepted s t (acceptedPair s))
    (ref : nativeResult s = .shared (shared (inputValue s) (peerPoint s))) : Returned s t := by
  refine ⟨r.pc,r.stack,r.savedRegs,?_,?_,?_⟩
  · rw [ref]; exact r.status
  · unfold OutputMatches
    rw [ref]
    exact r.bytes
  · intro p outside excluded
    exact r.outside p outside (excluded (by rw [ref];rfl))

theorem Nested.serial (c : Nested base s) :
    ∃ out events, Replay (imagesAt base) s events out ∧ Returned s out ∧ events.length ≤ acceptedBound := by
  obtain ⟨u,events,run,ready,count⟩ := validated c.entry c.loader
  cases peer : basePoint (initialKey s) with
  | none =>
    obtain ⟨path,r⟩ := peer_rejected c.entry run ready peer
    have ref : nativeResult s = .invalidPeer := by rw [nativeResult,derive_eq,peer]
    refine ⟨_,_,path,badPeer c.entry r ref,?_⟩
    change (events ++ observations restoreCode u).length ≤ acceptedBound
    rw [List.length_append,observations_length]
    have h : restoreCode.length = 15 := by decide +kernel
    unfold acceptedBound
    omega
  | some q =>
    letI : Prefix s := completePrefix s u events q
    have entry : Invocation base s := peer_accepted c.entry run ready count peer
    cases decision : valid (inputValue s) with
    | false =>
      obtain ⟨path,r⟩ := rejected_replay entry decision
      have ref : nativeResult s = .invalidScalar := by simp [nativeResult,derive_eq,peer,decision]
      refine ⟨_,rejectedEvents s,path,badScalar c.entry r ref,?_⟩
      simp only [rejectedEvents,List.length_append,observations_length]
      have h : gate.length + restoreCode.length ≤ 41 := by decide +kernel
      have := entry.count
      unfold acceptedBound
      omega
    | true =>
      obtain ⟨out,trace,path,r,bound⟩ := accepted_replay entry decision c.padding
      have ref : nativeResult s = .shared (shared (inputValue s) (peerPoint s)) := by
        simp [nativeResult,derive_eq,entry.peer,decision]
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
    t.reg 10#5 = BitVec.ofNat 64 (ecdhStatus i) ∧
    sharedPoint i = (if ecdhStatus i = 0 then some (secretAt t.mem (s.reg 12#5)) else none) ∧
    ∀ p, ¬(Crypto.Secp256k1.ECDH.RISCV64.frame s).Contains p →
      (ecdhStatus i = 0 → ¬(Crypto.Secp256k1.ECDH.RISCV64.output s).Contains p) →
      t.mem.cells p = s.mem.cells p := by
  have h : nativeResult s = Crypto.Secp256k1.ECDH.reference i.publicKey i.privateKey := by
    rw [nativeResult,pk,sk,Crypto.Secp256k1.ECDH.reference,EthLib.Base.ByteOrder.ofBE_eq_foldl]
    rfl
  have ac := supplier_ecdh i
  rw [← h] at ac
  have eq : statusCode (nativeResult s) = BitVec.ofNat 64 (ecdhStatus i) := by
    rw [← ac.status_eq]
    cases nativeResult s <;> rfl
  refine ⟨r.status.trans eq,?_,fun p h k => r.frame p h (fun z => k ?_)⟩
  · rw [ac.agrees.1,← ac.status_eq]
    have result := r.data
    unfold OutputMatches at result
    cases e : nativeResult s with
    | invalidPeer | invalidScalar => rfl
    | shared data =>
      rw [e] at result
      rw [as_bytes _ _ data result]
      rfl
  · rw [← ac.status_eq]
    cases e : nativeResult s <;> rw [e] at z <;> first | rfl | contradiction

end Discv5.DeriveKeys.Supplier.RISCV64
