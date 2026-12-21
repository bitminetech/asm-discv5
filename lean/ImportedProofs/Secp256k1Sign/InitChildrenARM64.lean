import ImportedProofs.Secp256k1Sign.InitChildAccessARM64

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

open EthLibIdentity.Cryptography.Secp256k1 (Fn)
variable {u v : State} {d : Fn}

def TableSafe (p : LeafPlan f) (s : State) (z : TableStates) (tr : TableTrace) :=
  (∀ e ∈ tr.id, EntrySet.ARM64.Granted (invoke p.link f .identity s) e) ∧
  (∀ e ∈ tr.key, EntrySet.ARM64.Granted (invoke p.link f .publicEntry (toPublic z.id)) e) ∧
  SetEndpoint.ARM64.AllDirect (invoke p.link f .endpoint (toEndpoint z.key)) tr.network ∧
  SetEndpoint.ARM64.AllNested (invoke p.link f .endpoint (toEndpoint z.key)) tr.network

theorem Setters.safe {tr z} (h : Setters g s a d z tr) : TableSafe p s z tr := by
  obtain ⟨_,first⟩ := h.identity
  obtain ⟨_,second⟩ := h.key
  obtain ⟨_,net⟩ := h.endpoint
  have bound := _root_.ARM64.discv5_set_endpoint.equal.memorySafety _ _ _ net.entry net.run
  exact ⟨(_root_.ARM64.discv5_entry_set.equal.memorySafety _ _ _ first.entry first.run).1,
    (_root_.ARM64.discv5_entry_set.equal.memorySafety _ _ _ second.entry second.run).1,
    bound.1,bound.2.1⟩

def TailSafe (p : LeafPlan f) (s : State) (tr : TailTrace) :=
  (tr.copied = [] ∧ tr.cleared = []) ∨
    ∃ u v, CopySafe (invoke p.link f .publish (publishState s)) u tr.copied ∧
      ZeroSafe (invoke p.link f .clear (clearState u)) v tr.cleared

theorem Tail.safe {tr} (h : Tail p s a t tr) : TailSafe p s tr := by
  cases h with
  | rollback => exact .inl ⟨rfl,rfl⟩
  | published _ start copy move next zero clear =>
    exact .inr ⟨_,_,CopyRun.safe (r := copy) move start.sitePC,
      ZeroRun.safe (r := zero) clear next.sitePC⟩

def ChildrenSafe (g : TablePlan p) (label : SeedLabel) (s : State) (a : Config) (t : State) :
    ChildTrace → Prop
  | .invalid tr => ∃ u v, Refused p s a u v tr ∧ StartSafe p s u tr
  | .built tr => ∃ d z, Transaction g label s a d z t tr ∧
      StartSafe p s z.front.zero tr.front.start ∧
      PointSafe p z.front.key z.front.secret z.front.expand d tr.front.point ∧
      EntropySafe p z.front.expand z.front.hash a tr.front.entropy ∧
      TableSafe p (atIdentity z.front.seed) z.table tr.table ∧
      SignRun p (toBuild z.table.network) z.sign a d tr.sign ∧
      TailSafe p (afterBuild z.sign) tr.tail

theorem ChildRun.safe {tr} (h : ChildRun g label s a t tr) : ChildrenSafe g label s a t tr := by
  cases h with
  | invalid run => exact ⟨_,_,run,run.2.1.safe⟩
  | built txn =>
    have h := txn.run
    exact ⟨_,_,txn,h.front.first.safe,h.front.point.safe,h.front.entropy.safe,
      h.table.safe,h.sign,txn.tail.safe⟩

end Discv5.Init.ARM64
