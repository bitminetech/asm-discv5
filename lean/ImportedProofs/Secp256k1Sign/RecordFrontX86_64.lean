import ImportedProofs.Secp256k1Sign.RecordBeforeX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire

structure HashLink where
  sha : Val
  keccak : Val
  sh : UInt32
  kw : UInt32

structure Resources (l : LinkLayout) (link : HashLink) (scope : BorrowScope) (a : Authority)
    (i : Cpu) (x : Input) (sk : Vector UInt8 32) : Prop where
  data : StateInput (byteView i.mem) (statePtr i) x sk
  room : SignSpace (statePtr i) (workPtr i) 1992
  before : BeforeAssets a l i
  hash : DigestAssets a (hashPC l i.rip) link.sha link.keccak (workPtr i) link.sh link.kw i
  sign : Mounted a (statePtr i) (workPtr i) (childPC l i.rip .sign) i
  held : Held scope (statePtr i) (workPtr i) (childPC l i.rip .sign)
  saved : ∀ q, savedAt i q → scope.protected q
  rights : ScopedAuthority scope a
  afterCall : AfterAssets a l i.rip (statePtr i) (workPtr i) i.mem
  backHash : canonical (i.rip + 187) = true
  backSign : canonical (i.rip + 211) = true
  mid : canonical (i.rip + 218) = true
  bounds : TextBounds (childPC l i.rip .sign)

structure FrontEvents where
  sequenceBytes : List RLPUInt.X86_64.Access
  fields : List RoundEvents
  header : List RLPHeader.X86_64.Access
  body : List Observation
  digest : List Event

def FrontEvents.ticks (e : FrontEvents) : Nat :=
  11 + e.sequenceBytes.length + 1 + (e.fields.map RoundEvents.ticks).sum + 2 + 5 +
  4 + e.header.length + 4 + e.body.length + 6 + e.digest.length + 4

structure Front (l : LinkLayout) (link : HashLink) (scope : BorrowScope) (a : Authority)
    (i : Cpu) (x : Input) (sk : Vector UInt8 32)
    (s t u v : Cpu) (e : FrontEvents) (c : Nested false .linux (childPC l i.rip .sign)) : Prop where
  payloadRun : PayloadRun (uintAuth a) (bytesAuth a) l x sk i s e.sequenceBytes e.fields
  contentRun : Enclosed (headerAuth a) (copyAuth a) l i.rip (statePtr i) (workPtr i) x sk i s t u e.header e.body
  digestRun : ∃ child, HashRun a l i.rip (statePtr i) (workPtr i) link.sha link.keccak link.sh link.kw x u v child ∧
    e.digest = allEvents (hashPC l i.rip) link.sha link.keccak (digestCall l i.rip u) (content x).length child
  signer : AtSigner l i.rip (statePtr i) i x sk (byteView i.mem) v c scope
  forward : c.cpu.flags.df = false
  grants : c.authority = a
  retained : RecordBuild.Stable (workPtr i) 1992 56 (byteView i.mem) (byteView c.cpu.mem)

variable {l : LinkLayout} {link : HashLink} {scope scope' : BorrowScope} {a b : Authority}
  {i j s t u v : Cpu} {x : Input} {sk sk' : Vector UInt8 32}
  {e : FrontEvents} {c : Nested false .linux (childPC l i.rip .sign)}
  {env : Environment scope} {tick : Nat}

theorem Resources.front (h : Resources l link scope a i x sk) (fit : (payload x).length ≤ 233) :
    ∃ s t u v e c, Front l link scope a i x sk s t u v e c := by
  obtain ⟨s,seqBytes,fields,first⟩ := h.before.payload h.data h.room h.sign.grant
  obtain ⟨t,u,header,body,second⟩ := first.enclose fit h.room h.sign.grant h.before.stack h.before.header h.before.body
  obtain ⟨v,child,third,c,site,auth⟩ :=
    second.reach h.data first h.room h.backHash h.backSign h.mid h.before.exit h.bounds h.hash h.sign
      h.held h.saved h.rights
  let digest := allEvents (hashPC l i.rip) link.sha link.keccak (digestCall l i.rip u) (content x).length child
  refine ⟨s,t,u,v,⟨seqBytes,fields,header,body,digest⟩,c,first,second,⟨child,third,rfl⟩,site,?_,auth,?_⟩
  · rw [site.issued.call];exact third.sign_position.2.2.2.1
  · rw [site.issued.call];exact (first.storage h.room).trans (second.sign_storage third h.room)

theorem Resources.decline (h : Resources l link scope a i x sk) (long : 233 < (payload x).length) :
    ∃ s seqBytes history, PayloadRun (uintAuth a) (bytesAuth a) l x sk i s seqBytes history ∧ ReturnPath i x sk s := by
  obtain ⟨s,seqBytes,fields,first⟩ := h.before.payload h.data h.room h.sign.grant
  obtain ⟨point,saved⟩ := first.reject long
  exact ⟨s,seqBytes,fields,first,point.return_path saved h.before.running h.before.returnOK⟩

theorem Front.public {s' t' u' v' e' d}
    (one : Front l link scope a i x sk s t u v e c)
    (two : Front l link scope' b j x sk' s' t' u' v' e' d)
    (base : i.rip = j.rip) (ptr : statePtr i = statePtr j) (sp : i.regs.rsp = j.regs.rsp) : e = e' := by
  obtain ⟨seqEq,rounds⟩ := one.payloadRun.public two.payloadRun base ptr sp
  have work : workPtr i = workPtr j := by rw [workPtr,workPtr,sp]
  have contentRun := one.contentRun
  obtain ⟨_,first,obs⟩ := one.digestRun
  obtain ⟨_,second,obs'⟩ := two.digestRun
  rw [base,ptr,work] at contentRun first
  rw [base] at obs
  obtain ⟨header,body,hash⟩ := contentRun.hash_public two.contentRun first second
  have digest := obs.trans (hash.trans obs'.symm)
  cases e;cases e'
  simp only at seqEq rounds header body digest
  rw [seqEq,rounds,header,body,digest]

end Discv5.RecordBuild.X86_64
