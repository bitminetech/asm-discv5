import ImportedProofs.Secp256k1Sign.InitTravelRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

def TableApart (g : TablePlan p) (m : RegisterMachine) :=
  ∀ i < size p, ¬ EntrySet.RISCV64.OwnsWrite g.place m
    (g.place.physical (f.base + BitVec.ofNat 64 i))

def NetworkApart (g : TablePlan p) (m : RegisterMachine) :=
  ∀ i < size p, ¬ SetEndpoint.RISCV64.OwnsPhysical g.place m
    (g.place.physical (f.base + BitVec.ofNat 64 i))

/-- Grants are issued at the machine reached by JAL. A callee execution
    and its resulting machine are produced only after taking the grant. -/
structure Hardware (q : Boot g label a) extends Platform q where
  zero : ∀ {xs ys s m e}, Gate q xs ys s e m → e = .stage ∨ e = .clear →
    ∃ r : ZeroLoan p e s, r.m = m
  key : ∀ {xs ys s m}, Gate q xs ys s .publicKey m →
    ∃ r : KeyAccess p.link f s, r.key.machine = m ∧ r.key.layout = p.layout ∧
      r.key.ordinary = p.ordinary
  copy : ∀ {xs ys s m e}, Gate q xs ys s e m → e = .secret ∨ e = .publish →
    ∃ r : CopyLoan p e s, r.m = m
  expand : ∀ {xs ys s m}, Gate q xs ys (atExpand s) .decompress m →
    ExpandAccess (invoke p.link f .decompress (atExpand s)) ∧
    OutsidePoint p s f.base (size p) ∧
    ∃ scope, Expand.Live p.layout p.ordinary m (invoke p.link f .decompress (atExpand s)) scope
  digest : ∀ {xs ys s m}, Gate q xs ys s .hash m →
    OutsideDigest p s f.base (size p) ∧ ∃ r : DigestAccess p s, r.m = m
  entropy : ∀ {xs ys s m}, Gate q xs ys s .reseed m →
    OutsideSeed p label s f.base (size p) ∧ ∃ r : SeedAccess p label s, r.m = m
  entry : ∀ {xs ys s m e}, Gate q xs ys s e m → e = .identity ∨ e = .publicEntry →
    TableApart g m ∧ ∃ r : EntryLoan g e s, r.m = m
  endpoint : ∀ {xs ys s m}, Gate q xs ys s .endpoint m →
    NetworkApart g m ∧ ∃ r : EndpointLoan g .endpoint s, r.m = m
  sign : ∀ {xs ys s m d}, Gate q xs ys s .build m → a.scalar = some d →
    ∀ site : BuildSite f s a d, ∃ r : SignLoan p site (a.record d), r.grant.entered = m

theorem Hardware.staging (h : Hardware q) :
    ∃ r : ZeroLoan p .stage (startCPU q.cpu),
      Gate q [(.args .stage,q.cpu)] [] (startCPU q.cpu) .stage r.m := by
  have start := q.access.stage.front.launch
  have stage := (Reached.start q).step h.toPlatform (.args .stage) ⟨rfl,start⟩ rfl
  obtain ⟨m,jump⟩ := stage.jump h.toPlatform start.stage.sitePC
  obtain ⟨r,rfl⟩ := h.zero jump (.inl rfl)
  exact ⟨r,jump⟩

end Discv5.Init.RISCV64
