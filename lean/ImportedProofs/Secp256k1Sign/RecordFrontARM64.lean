import ImportedProofs.Secp256k1Sign.RecordBeforeARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire

structure HashLink where
  copy : Address
  sha : Address
  keccak : Address
  words : CallWords

structure Resources (l : LinkLayout) (link : HashLink) (scope : BorrowScope) (a : Authority)
    (i : State) (x : Input) (sk : Vector UInt8 32) : Prop where
  data : StateInput i.mem (statePtr i) x sk
  room : SignSpace (statePtr i) (workPtr i) 2032
  before : BeforeAssets l i
  hash : DigestAssets (target l i.pc .digest) link.copy link.sha link.keccak (workPtr i) link.words i
  sign : Mounted a (statePtr i) (workPtr i) (target l i.pc .sign) i
  held : Held scope (statePtr i) (workPtr i) (target l i.pc .sign)
  saved : ∀ q, savedAt i q → scope.protected q
  rights : ScopedPermissions scope i.mem
  afterCall : AfterAssets l i.pc (statePtr i) (workPtr i) i.mem

structure FrontEvents where
  sequenceBytes : List RLPUInt.ARM64.Access
  fields : List RoundEvents
  header : List RLPHeader.ARM64.Access
  body : List Observation
  digest : CallTrace

/-- Native instruction counts through the signing branch, inclusive.
    Blocks start at 0, 0x30, 0x60, 0x74, 0x84, 0x90 and 0xac. -/
def FrontEvents.ticks (e : FrontEvents) : Nat :=
  12 + e.sequenceBytes.length + 3 + (e.fields.map RoundEvents.ticks).sum + 5 +
  4 + e.header.length + 3 + e.body.length + 7 + e.digest.length + 4

structure Front (l : LinkLayout) (link : HashLink) (scope : BorrowScope) (a : Authority)
    (fpcr : BitVec 32) (i : State) (x : Input) (sk : Vector UInt8 32)
    (s t u v : State) (e : FrontEvents) (c : Nested false .linux (target l i.pc .sign)) : Prop where
  payloadRun : PayloadRun l x sk i s e.sequenceBytes e.fields
  contentRun : Enclosed l i.pc (statePtr i) (workPtr i) x sk i s t u e.header e.body
  digestRun : HashRun l i.pc (statePtr i) (workPtr i) link.copy link.sha link.keccak link.words x u v e.digest
  signer : AtSigner l i.pc (statePtr i) i x sk i.mem v c scope
  control : c.fpcr = fpcr
  grants : c.authority = a
  retained : RecordBuild.Stable (workPtr i) 2032 96 i.mem c.cpu.mem

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i s t u v : State} {x : Input} {sk sk' : Vector UInt8 32} {fpcr : BitVec 32}
  {e : FrontEvents} {c : Nested false .linux (target l i.pc .sign)}

theorem Resources.front (h : Resources l link scope a i x sk) (fpcr : BitVec 32)
    (fit : (payload x).length ≤ 233) :
    ∃ s t u v e c, Front l link scope a fpcr i x sk s t u v e c := by
  obtain ⟨s,seqBytes,fields,first⟩ := h.before.payload h.data h.room h.sign.grant
  obtain ⟨t,u,header,body,second⟩ := first.enclose fit h.room h.sign.grant h.before.header h.before.body
  obtain ⟨v,digest,third,c,site,ctl,auth⟩ :=
    second.reach h.data first h.room h.hash h.sign h.held h.saved h.rights fpcr
  refine ⟨s,t,u,v,⟨seqBytes,fields,header,body,digest⟩,c,first,second,third,site,ctl,auth,?_⟩
  rw [site.issued.call]
  exact (first.storage h.room).trans (second.sign_storage third h.room)

theorem Resources.decline (h : Resources l link scope a i x sk) (long : 233 < (payload x).length) :
    ∃ s seqBytes history, PayloadRun l x sk i s seqBytes history ∧ ReturnPath i x sk s := by
  obtain ⟨s,seqBytes,fields,first⟩ := h.before.payload h.data h.room h.sign.grant
  obtain ⟨point,saved⟩ := first.reject long
  exact ⟨s,seqBytes,fields,first,point.return_path saved h.before.restore⟩

theorem Front.public {j s' t' u' v' e' d fpcr'}
    (one : Front l link scope a fpcr i x sk s t u v e c)
    (two : Front l link scope' b fpcr' j x sk' s' t' u' v' e' d)
    (base : i.pc = j.pc) (ptr : statePtr i = statePtr j) (sp : i.sp = j.sp) : e = e' := by
  obtain ⟨seqEq,rounds⟩ := one.payloadRun.public two.payloadRun base ptr sp
  have work : workPtr i = workPtr j := by rw [workPtr,workPtr,sp]
  have contentRun := one.contentRun
  have digestRun := one.digestRun
  rw [base,ptr,work] at contentRun digestRun
  obtain ⟨header,body,digest⟩ := contentRun.hash_public two.contentRun digestRun two.digestRun
  cases e;cases e'
  simp only at seqEq rounds header body digest
  rw [seqEq,rounds,header,body,digest]

end Discv5.RecordBuild.ARM64
