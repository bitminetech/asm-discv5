import ImportedProofs.Discv5LookupAdvance.ARM64DistancePost
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

/-- Loader identities and platform grants at a nested request. The
    lookup supplies the ABI state, stack geometry and table contents. -/
structure LookupHost (c : Driver l i a code initial) : Prop where
  callerImage : ImageLoaded initial.pc initial.mem
  callerCodeValid : (callerCode initial).Valid
  stackWrite : initial.mem.canWrite (stack initial).base 96 = true
  continuationSeparate : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ q, (callerCode initial).Contains q → code q
  read : (first initial).mem.canRead (l.scratch.base+8#64) 8 = true
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q
  guard : ∀ op s, Reached c op s → Guard initial s
  target : ∀ j, (c j).base = childPC initial.pc .send
  stop : ∀ j, (c j).stop = (sitePC initial.pc 59)
  inspect : ∀ (j : Fin 32) s, Reached c (.body (.test j.val)) s →
    Inv l i a code initial (.inspect j.val) s →
    s.mem.canRead ((record l j.val).base+124) 1 = true
  empty : ∀ s, Reached c (.body .full) s →
    Inv l i a code initial (.inspect 32) s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  clear : ∀ (j : Fin 32) s, Reached c (.clear j) s →
    Inv l i a code initial (.free j) s →
    ClearMapping (clearCall initial.pc s) code
  copy : ∀ (j : Fin 32) s, Reached c (.node j) s →
    Inv l i a code initial (.clear j) s →
    CopyMapping (nodeCall initial.pc s) code
  fill : ∀ (j : Fin 32) s, Reached c (.body (.fill j)) s →
    Inv l i a code initial (.copied j) s →
    FillGrant l i a j initial s
  found : ∀ (j : Fin 32) s, Reached c (.body .found) s →
    Inv l i a code initial (.stored j) s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  format : ∀ (j : Fin 32) s, Reached c (.message j) s →
    Inv l i a code initial (.ready j) s →
    RequestMessage.ARM64.DispatchMapping (messageCall initial.pc s) code
  transport : ∀ (j : Fin 32) s, Reached c (.send j) s →
    Inv l i a code initial (.formatted j) s →
    ∃ v : (selectSlot l j).Valid (packet l a i initial.mem),
      SendMessage.ARM64.ReplyHost v (c j) (sendCall initial.pc s)
  nonce : ∀ (j : Fin 32) s, Reached c (.nonce j) s →
    Inv l i a code initial (.sent j) s →
    CopyMapping (nonceCall initial.pc s) code

theorem LookupHost.boundary {c : Driver l i a code initial}
    (host : LookupHost c) (origin : Start l i a code initial) :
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

end Discv5.RequestStart.ARM64
