import ImportedProofs.Discv5LookupAdvance.RISCV64DistancePost
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

open Discv5.Bucket.RISCV64 (Stable)

/-- Loader identities and platform grants at a nested request. The
    lookup supplies the ABI state, stack geometry and table contents. -/
structure LookupHost (c : Driver p base l i a code initial) : Prop where
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link initial)
  callerLoaded : ImageMapped (view p initial) base linkedBytes
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p initial t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p initial t → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  image : ∀ q, (callerCode base).Contains q → code q
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem → Ready p t base (link initial)
  read : WordRead p (put (first p base initial l a) .nextPC (fallPC base 19)) (l.scratch.base+8#64)
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q
  guard : ∀ op s, Reached c op s → Guard p base initial s
  target : ∀ j, (c j).base = childPC base .send
  stop : ∀ j, (c j).stop = (sitePC base 64)
  inspect : ∀ (j : Fin 32) s, Reached c (.body (.test j.val)) s →
    Inv p base l i a code initial (.inspect j.val) s →
    ByteRead p (put s .nextPC (fallPC base 24)) ((record l j.val).base+124#64)
  empty : ∀ s, Reached c (.body .full) s →
    Inv p base l i a code initial (.inspect 32) s →
    ExitPlatform p initial (full base s) base
  clear : ∀ (j : Fin 32) s, Reached c (.clear j) s →
    Inv p base l i a code initial (.free j) s →
    ClearMapping p (childPC base .zero) (clearCall s base (record l j.val).base) code
  copy : ∀ (j : Fin 32) s, Reached c (.node j) s →
    Inv p base l i a code initial (.clear j) s →
    CopyMapping p (childPC base .copy) (nodeCall s base (record l j.val).base a.node) code
  fill : ∀ (j : Fin 32) s, Reached c (.body (.fill j)) s →
    Inv p base l i a code initial (.copied j) s →
    FillGrant p base l i a j initial s
  found : ∀ (j : Fin 32) s, Reached c (.body .found) s →
    Inv p base l i a code initial (.stored j) s →
    ExitPlatform p initial (found base (record l j.val).base s) base
  format : ∀ (j : Fin 32) s, Reached c (.message j) s →
    Inv p base l i a code initial (.ready j) s →
    RequestMessage.RISCV64.DispatchMapping p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message) code
  transport : ∀ (j : Fin 32) s, Reached c (.send j) s →
    Inv p base l i a code initial (.formatted j) s →
    ∃ v : (selectSlot l j).Valid (packet l a i (ramView p initial)),
      SendMessage.RISCV64.ReplyHost v (c j) (sendCall s base l.scratch.base (record l j.val).base)
  nonce : ∀ (j : Fin 32) s, Reached c (.nonce j) s →
    Inv p base l i a code initial (.sent j) s →
    CopyMapping p (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) code

theorem LookupHost.boundary {c : Driver p base l i a code initial}
    (host : LookupHost c) (origin : Start p base l i a code initial) :
    Boundary c := by
  exact ⟨{
    origin := origin
    guard := host.guard
    target := host.target
    stop := host.stop
    inspect := host.inspect
    empty := host.empty
    clear := host.clear
    copy := host.copy
    fill := host.fill
    found := host.found
    format := host.format
    transport := host.transport
    nonce := host.nonce },host.fetch,host.data⟩

end Discv5.RequestStart.RISCV64
