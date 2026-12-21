import ImportedProofs.Secp256k1Sign.InitOperandRISCV64
import ImportedProofs.Secp256k1Sign.InitInstalledRISCV64
import ImportedProofs.Secp256k1Sign.InitExpandNativeRISCV64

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

inductive CalleeTrace
  | zero (tr : ZeroTrace)
  | copy (tr : CopyTrace)
  | derive (tr : List (List Access))
  | expand (tr : List (List Access))
  | digest (tr : DigestTrace)
  | seed (tr : SeedTrace)
  | entry (tr : EntryTrace)
  | network (tr : EndpointTrace)
  | sign (tr : SignTrace)

/-- At each call, both machine indices belong to the callee's actual execution. -/
inductive Child (g : TablePlan p) (label : SeedLabel) (a : Config) (s : CPU) :
    Edge → RegisterMachine → CalleeTrace → CPU → RegisterMachine → Prop where
  | zero {e len tr last} (r : ZeroLoan p e s)
      (site : (e = .stage ∧ len = 2096) ∨ (e = .clear ∧ len = 243296))
      (entry : Zero.RISCV64.Entry p.zero p.ordinary (f.target p.link e) r.m)
      (run : Zeroed len p.zero (f.target p.link e) r.m last tr)
      (out : Projected p.layout p.ordinary r.m last (invoke p.link f e s)) :
      Child g label a s e r.m (.zero tr) (projection p.layout last (invoke p.link f e s)) last
  | copy {e len tr last} (r : CopyLoan p e s)
      (site : (e = .secret ∧ len = 32) ∨ (e = .publish ∧ len = 2096))
      (entry : Copy.RISCV64.Entry p.copy (f.target p.link e) r.m)
      (run : Copied len p.copy (f.target p.link e) r.m last tr)
      (out : Projected p.layout p.copy.ordinary r.m last (invoke p.link f e s)) :
      Child g label a s e r.m (.copy tr) (projection p.layout last (invoke p.link f e s)) last
  | derive {t tr last} (r : KeyAccess p.link f s) (layout : r.key.layout = p.layout)
      (ordinary : r.key.ordinary = p.ordinary)
      (run : KeyCall.Return r.key r.env a (t,last) tr) :
      Child g label a s .publicKey r.key.machine (.derive tr) t last
  | expand {t tr d m n scope ticks out}
      (run : Expand.Return (invoke p.link f .decompress s) t d tr)
      (native : Expand.Native p.layout p.ordinary m (invoke p.link f .decompress s)
        d scope ticks tr n out) :
      Child g label a s .decompress m (.expand tr) t n
  | digest {t tr last} (r : DigestAccess p s)
      (run : HashCall.Return p.layout p.copy (IDSign.RISCV64.hashImage p.link)
        (invoke p.link f .hash s) r.plan r.m last t tr) :
      Child g label a s .hash r.m (.digest tr) t last
  | seed {t tr last} (r : SeedAccess p label s)
      (run : Reseeding.Return p.layout label p.copy (reseedImage p.link) (f.target p.link .reseed)
        (invoke p.link f .reseed s) r.m a r.plan tr t last) :
      Child g label a s .reseed r.m (.seed tr) t last
  | entry {e tr last} (r : EntryLoan g e s)
      (site : e = .identity ∨ e = .publicEntry)
      (entry : EntrySet.RISCV64.Entry g.place r.m (f.target p.link e))
      (run : EntrySet.RISCV64.Completed (f.target p.link e) r.m last tr)
      (out : Projected p.layout g.place.ordinary r.m last (invoke p.link f e s)) :
      Child g label a s e r.m (.entry tr) (projection p.layout last (invoke p.link f e s)) last
  | endpoint {tr last} (r : EndpointLoan g .endpoint s)
      (entry : SetEndpoint.RISCV64.Entry g.place r.m (f.target p.link .endpoint))
      (run : SetEndpoint.RISCV64.Completed g.place (f.target p.link .endpoint) r.m last tr)
      (out : Projected p.layout g.place.ordinary r.m last (invoke p.link f .endpoint s)) :
      Child g label a s .endpoint r.m (.network tr) (projection p.layout last (invoke p.link f .endpoint s)) last
  | sign {d x v tr last} {site : BuildSite f s a d} (r : SignLoan p site x)
      (run : (site.mount r.grant r.cpu r.input).Scheduled r.env r.tick v last tr) :
      Child g label a s .build r.grant.entered (.sign tr) (afterBuild v) last

end Discv5.Init.RISCV64
