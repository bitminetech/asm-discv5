import ImportedProofs.Secp256k1Sign.InitCostARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64
open Discv5.RecordChange.ARM64 (linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope AccessEvent EnvironmentAccess DataRace)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : State} {a : Config} {l : LinkLayout} {scope : BorrowScope}
    {back key rc : Address}

open Crypto.Baseline (CallAccess)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (cpuCallScope)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
variable {u v : State} {d : Fn}

def ZeroSafe (s t : State) (tr : ZeroTrace) :=
  Zero.ARM64.Entry s ∧ Zero.ARM64.Completed s t tr ∧ ∀ e ∈ tr, Zero.ARM64.Granted s e

def CopySafe (s t : State) (tr : CopyTrace) :=
  Copy.ARM64.Entry s ∧ Copy.ARM64.Completed s t tr ∧ ∀ e ∈ tr, Copy.ARM64.Granted s e

theorem ZeroRun.safe {e len tr} {r : ZeroLoan p e s}
    (run : ZeroRun r len t tr) (pos : At f s (site e)) :
    ZeroSafe (invoke p.link f e s) t tr :=
  ⟨r.entry pos,run.1,(_root_.ARM64.discv5_zero.equal.memorySafety _ _ _ (r.entry pos) run.1).1⟩

theorem CopyRun.safe {e len tr} {r : CopyLoan p e s}
    (run : CopyRun r len t tr) (pos : At f s (site e)) :
    CopySafe (invoke p.link f e s) t tr :=
  ⟨r.entry pos,run.1,(_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ (r.entry pos) run.1).1⟩

def StartSafe (p : LeafPlan f) (s u : State) (tr : StartTrace) :=
  ZeroSafe (invoke p.link f .stage (startCPU s)) u tr.zero ∧
    ∀ e ∈ tr.derive, CallAccess (cpuCallScope (f.target p.link .publicKey)
      (invoke p.link f .publicKey (atKey u))) (observedAccessEvent e)

theorem Started.safe {tr} (h : Started p s u v a tr) : StartSafe p s u tr := by
  obtain ⟨r,run⟩ := h.stage
  obtain ⟨_,_,key⟩ := h.key
  exact ⟨ZeroRun.safe (r := r) run h.launch.stage.sitePC,key.access⟩

def PointSafe (p : LeafPlan f) (s u v : State) (d : Fn) (tr : PointTrace) :=
  CopySafe (invoke p.link f .secret (atSecret s)) u tr.copy ∧
    ∃ auth, ExpandAccess (invoke p.link f .decompress (atExpand u)) auth ∧
      Expand.Return (invoke p.link f .decompress (atExpand u)) v d auth tr.expand ∧
      ∀ e ∈ tr.expand, CallAccess auth (observedAccessEvent e)

theorem PointRun.safe {tr} (h : PointRun p s u v a d tr) : PointSafe p s u v d tr := by
  obtain ⟨r,run⟩ := h.move
  obtain ⟨auth,entry,point⟩ := h.point
  exact ⟨CopyRun.safe (r := r) run h.initial.sitePC,auth,entry,point,point.access⟩

def EntropySafe (p : LeafPlan f) (s t : State) (a : Config) (tr : EntropyTrace) :=
  (∀ e ∈ tr.hash.accesses, CallAccess (Hash.ARM64.wrapperScope (f.target p.link .hash)
    (digestLink p.link f).copy (digestLink p.link f).sha (digestLink p.link f).keccak
    (invoke p.link f .hash (atHash s))) e) ∧
  ∀ e ∈ tr.seed, CallAccess (Reseed.ARM64.reseedScope (f.target p.link .reseed)
    (digestLink p.link f).sha (invoke p.link f .reseed (atSeed t a))) (observedAccessEvent e)

theorem EntropyRun.safe {tr} (h : EntropyRun p label s t u a d tr) :
    EntropySafe p s t a tr := by
  have entry := h.hash.site.loan h.hash.call.1.grant
  obtain ⟨_,seed⟩ := h.seed.call
  exact ⟨(_root_.ARM64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ entry h.hash.call.2.1).1,
    seed.access⟩

end Discv5.Init.ARM64
