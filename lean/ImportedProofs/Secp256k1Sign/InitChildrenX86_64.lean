import ImportedProofs.Secp256k1Sign.InitChildAccessX86_64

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

open EthLibIdentity.Cryptography.Secp256k1 (Fn)
variable {u v : Cpu} {d : Fn}

def TableSafe (g : TablePlan p) (s : Cpu) (z : TableStates) (tr : TableTrace) :=
  ∃ (first : EntryLoan g .identity s) (second : EntryLoan g .publicEntry (toPublic z.id))
      (net : EndpointLoan g .endpoint (toEndpoint z.key)),
    (∀ e ∈ tr.id, EntrySet.X86_64.Granted first.rights (invoke p.link f .identity s) e) ∧
    (∀ e ∈ tr.key, EntrySet.X86_64.Granted second.rights (invoke p.link f .publicEntry (toPublic z.id)) e) ∧
    SetEndpoint.X86_64.AllGranted net.rights (invoke p.link f .endpoint (toEndpoint z.key)) tr.network

theorem Setters.safe {tr z} (h : Setters g s a d z tr) : TableSafe g s z tr := by
  obtain ⟨r,first⟩ := h.identity
  obtain ⟨w,second⟩ := h.key
  obtain ⟨k,net⟩ := h.endpoint
  have bound := _root_.X86_64.discv5_set_endpoint.equal.memorySafety _ _ _ _ net.entry net.run
  exact ⟨r,w,k,(_root_.X86_64.discv5_entry_set.equal.memorySafety _ _ _ _ first.entry first.run),
    (_root_.X86_64.discv5_entry_set.equal.memorySafety _ _ _ _ second.entry second.run),
    bound.1⟩

def TailSafe (p : LeafPlan f) (s : Cpu) (tr : TailTrace) :=
  (tr.copied = [] ∧ tr.cleared = []) ∨
    ∃ u v, CopySafe (invoke p.link f .publish (publishState s)) u tr.copied ∧
      ZeroSafe (invoke p.link f .clear (clearState u)) v tr.cleared

theorem Tail.safe {tr} (h : Tail p s a t tr) : TailSafe p s tr := by
  cases h with
  | rollback => exact .inl ⟨rfl,rfl⟩
  | published _ start copy move next zero clear =>
    exact .inr ⟨_,_,CopyRun.safe (r := copy) move start.sitePC,
      ZeroRun.safe (r := zero) clear next.sitePC⟩

def ChildrenSafe (g : TablePlan p) (label : SeedLabel) (s : Cpu) (a : Config) (t : Cpu) :
    ChildTrace → Prop
  | .invalid tr => ∃ u v, Refused p s a u v tr ∧ StartSafe p s u tr
  | .built tr => ∃ d z, Transaction g label s a d z t tr ∧
      StartSafe p s z.front.zero tr.front.start ∧
      PointSafe p z.front.key z.front.secret z.front.expand d tr.front.point ∧
      EntropySafe p label z.front.expand z.front.hash a tr.front.entropy ∧
      TableSafe g (atIdentity z.front.seed) z.table tr.table ∧
      SignRun p (toBuild z.table.network) z.sign a d tr.sign ∧
      TailSafe p (afterBuild z.sign) tr.tail

theorem ChildRun.safe {tr} (h : ChildRun g label s a t tr) : ChildrenSafe g label s a t tr := by
  cases h with
  | invalid run => exact ⟨_,_,run,run.2.1.safe⟩
  | built txn =>
    have h := txn.run
    exact ⟨_,_,txn,h.front.first.safe,h.front.point.safe,h.front.entropy.safe,
      h.table.safe,h.sign,txn.tail.safe⟩

end Discv5.Init.X86_64
