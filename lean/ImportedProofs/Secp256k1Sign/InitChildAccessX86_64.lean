import ImportedProofs.Secp256k1Sign.InitCostX86_64

namespace Discv5.Init.X86_64

open X86
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64 (Covered covered_add covered_self parent_append popTrace popped_view)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state caller_enter_execution)
set_option maxRecDepth 46000
set_option maxHeartbeats 6800000

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction release_step pop_step)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Poly1305.X86_64 (callerEnter move)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)


open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot releaseFrame)

open Crypto.Baseline (BorrowScope AccessEvent)
variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : Cpu} {a : Config} {l : LinkLayout} {scope : BorrowScope}

open Crypto.Baseline (CallAccess)
open Crypto.X86_64 (ReportedAccess)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
variable {u v : Cpu} {d : Fn}

def ZeroSafe (s t : Cpu) (tr : ZeroTrace) :=
  ∃ grants, Zero.X86_64.Entry grants s ∧ Zero.X86_64.Completed s t tr ∧ ∀ e ∈ tr, Zero.X86_64.Granted grants s e

def CopySafe (s t : Cpu) (tr : CopyTrace) :=
  ∃ grants, Copy.X86_64.Entry grants s ∧ Copy.X86_64.Completed s t tr ∧ ∀ e ∈ tr, Copy.X86_64.Granted grants s e

theorem ZeroRun.safe {e len tr} {r : ZeroLoan p e s}
    (run : ZeroRun r len t tr) (pos : At f s (site e)) :
    ZeroSafe (invoke p.link f e s) t tr :=
  ⟨r.g,r.entry pos,run.1,(_root_.X86_64.discv5_zero.equal.memorySafety _ _ _ _ (r.entry pos) run.1).1⟩

theorem CopyRun.safe {e len tr} {r : CopyLoan p e s}
    (run : CopyRun r len t tr) (pos : At f s (site e)) :
    CopySafe (invoke p.link f e s) t tr :=
  ⟨r.g,r.entry pos,run.1,(_root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ (r.entry pos) run.1).1⟩

def StartSafe (p : LeafPlan f) (s u : Cpu) (tr : StartTrace) :=
  ZeroSafe (invoke p.link f .stage (startCPU s)) u tr.zero ∧
    ∃ r : KeyAccess p.link f (atKey u), KeyFence (p := p) r ∧
      ∀ e ∈ tr.derive, CallAccess r.scope (ReportedAccess e.1 e.2.1 e.2.2)

theorem Started.safe {tr} (h : Started p s u v a tr) : StartSafe p s u tr := by
  obtain ⟨r,run⟩ := h.stage
  obtain ⟨k,fence,key⟩ := h.key
  exact ⟨ZeroRun.safe (r := r) run h.launch.stage.sitePC,k,fence,key.ran.accesses⟩

def PointSafe (p : LeafPlan f) (s u v : Cpu) (d : Fn) (tr : PointTrace) :=
  CopySafe (invoke p.link f .secret (atSecret s)) u tr.copy ∧
    ∃ auth, ExpandAccess (invoke p.link f .decompress (atExpand u)) auth ∧
      Expand.Return (invoke p.link f .decompress (atExpand u)) v d auth tr.expand ∧
      ∀ e ∈ tr.expand, CallAccess
        (Imported.Secp256k1Decompress.X86_64.scope (invoke p.link f .decompress (atExpand u)))
        (ReportedAccess e.1 e.2.1 e.2.2)

theorem PointRun.safe {tr} (h : PointRun p s u v a d tr) : PointSafe p s u v d tr := by
  obtain ⟨r,run⟩ := h.move
  obtain ⟨auth,entry,point⟩ := h.point
  exact ⟨CopyRun.safe (r := r) run h.initial.sitePC,auth,entry,point,point.access⟩

def EntropySafe (p : LeafPlan f) (label : SeedLabel) (s t : Cpu) (a : Config) (tr : EntropyTrace) :=
  (∀ e ∈ tr.hash, CallAccess (Hash.X86_64.scope (invoke p.link f .hash (atHash s)) 64
    (f.target p.link .hash) (digestLink p.link f).sha (digestLink p.link f).keccak)
      (ReportedAccess e.1 e.2.1 e.2.2)) ∧
  ∃ r : SeedAccess p label (atSeed t a), ∀ e ∈ tr.seed.events, Reseed.X86_64.Authorized r.auth e

theorem EntropyRun.safe {tr} (h : EntropyRun p label s t u a d tr) :
    EntropySafe p label s t a tr := by
  obtain ⟨⟨r⟩,xs,hash,eq⟩ := h.hash.call
  have entry := h.hash.site.loan r.grant
  obtain ⟨loan,seed⟩ := h.seed.call
  refine ⟨?_,loan,seed.access⟩
  rw [eq]
  exact fun e he => ((_root_.X86_64.discv5_hash.equal.memorySafety _ _ _ _ _ _ _ _ _ _ entry hash.1).2 e he).1

end Discv5.Init.X86_64
