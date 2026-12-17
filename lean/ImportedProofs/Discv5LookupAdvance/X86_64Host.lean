import ImportedProofs.Discv5LookupAdvance.X86_64DistancePost
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

/-- Loader identities and platform grants at a nested request. The
    lookup supplies the ABI state, stack geometry and table contents. -/
structure LookupHost (auth : MsgFinish.X86_64.Authority) (c : Driver l i a code initial) : Prop where
  ownImage : ImageLoaded initial.rip initial.mem
  codeValid : (callerCode initial).Valid
  returnOutside : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ q, (callerCode initial).Contains q → code q
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q
  guard : ∀ op s, Reached c op s → Guard initial s
  target : ∀ j, (c j).base = childPC initial.rip .send
  stop : ∀ j, (c j).stop = (sitePC initial.rip 56)
  inspect : ∀ (j : Fin 32) s, Reached c (.body (.test j.val)) s →
    Inv l i a code initial (.inspect j.val) s →
    True
  empty : ∀ s, Reached c (.body .full) s →
    Inv l i a code initial (.inspect 32) s →
    True
  clear : ∀ (j : Fin 32) s, Reached c (.clear j) s →
    Inv l i a code initial (.free j) s →
    ClearMapping auth (clearCall initial.rip s) code
  copy : ∀ (j : Fin 32) s, Reached c (.node j) s →
    Inv l i a code initial (.clear j) s →
    CopyMapping auth (nodeCall initial.rip s) code
  fill : ∀ (j : Fin 32) s, Reached c (.body (.fill j)) s →
    Inv l i a code initial (.copied j) s →
    FillGrant l i a j initial s
  found : ∀ (j : Fin 32) s, Reached c (.body .found) s →
    Inv l i a code initial (.stored j) s →
    True
  format : ∀ (j : Fin 32) s, Reached c (.message j) s →
    Inv l i a code initial (.ready j) s →
    RequestMessage.X86_64.DispatchMapping auth (messageCall initial.rip s) code
  transport : ∀ (j : Fin 32) s, Reached c (.send j) s →
    Inv l i a code initial (.formatted j) s →
    ∃ v : (selectSlot l j).Valid (packet l a i (byteView initial.mem)),
      SendMessage.X86_64.ReplyHost v (c j) (sendCall initial.rip s)
  nonce : ∀ (j : Fin 32) s, Reached c (.nonce j) s →
    Inv l i a code initial (.sent j) s →
    CopyMapping auth (nonceCall initial.rip s) code

theorem LookupHost.boundary {auth : MsgFinish.X86_64.Authority} {c : Driver l i a code initial}
    (host : LookupHost auth c) (origin : Start l i a code initial) :
    Boundary auth c := by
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

end Discv5.RequestStart.X86_64
