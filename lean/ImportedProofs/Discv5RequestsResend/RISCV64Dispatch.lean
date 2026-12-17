import ImportedProofs.Discv5RequestsResend.RISCV64Branch
noncomputable section

namespace Discv5.RequestsResend.RISCV64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

theorem Holding.select (h : Holding l j s) : Holding (selectSlot l j) j s :=
  ⟨h.arch,h.sp,h.work,h.slot,h.scratchAligned,h.stateAligned,h.saved⟩

theorem Holding.erase (h : Holding (selectSlot l j) j s) : Holding l j s :=
  ⟨h.arch,h.sp,h.work,h.slot,h.scratchAligned,h.stateAligned,h.saved⟩

theorem format_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.ready j) s) (guard : Guard p base initial s)
    (host : RequestMessage.RISCV64.DispatchMapping p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message) code) :
    Total (Step c) (Audit c) (.message j) s (Inv p base l i a code initial (.formatted j)) := by
  obtain ⟨h,selected⟩ := w
  obtain ⟨g,data⟩ := selected.source o
  have hold : Holding (selectSlot l j) j s := (h.holds o).select
  obtain ⟨en,atCall⟩ := format_entry g hold data host
  apply invoke_message o h guard atCall en
  intro t ys run
  obtain ⟨back,saved,payload,stable,loan⟩ := format_return g hold data en run o.linear.unique
  exact ⟨stable.actions,h.resume back saved.erase loan,payload,_,selected,stable,loan⟩

theorem send_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.formatted j) s) (guard : Guard p base initial s)
    (dest : (c j).base = childPC base .send) (stop : (c j).stop = (sitePC base 42))
    (host : ∃ v : (selectSlot l j).Valid ((issue l (ramView p initial) a i j).input),
      SendMessage.RISCV64.ReplyHost v (c j) (sendCall s base l.scratch.base (record l j.val).base)) :
    Total (Step c) (Audit c) (.send j) s (Inv p base l i a code initial (.sent j)) := by
  obtain ⟨h,payload,r,selected,stable,loan⟩ := w
  obtain ⟨g,data⟩ := selected.source o
  have hold : Holding (selectSlot l j) j s := (h.holds o).select
  obtain ⟨v,host⟩ := host
  have en := (transport_entry g hold rfl data.valid payload dest stop host).1
  apply invoke_send o h guard dest stop en
  intro t ys run
  obtain ⟨back,saved,ptr,out,safe,race⟩ := transport_return g hold data.valid payload en run
  exact ⟨out,safe,race,h.resume back saved.erase out.text,ptr,r,selected,
    out.prepend (g.packet data.valid) stable loan⟩

theorem nonce_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.sent j) s) (guard : Guard p base initial s)
    (host : CopyMapping p (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) code) :
    Total (Step c) (Audit c) (.nonce j) s (Inv p base l i a code initial (.stored j)) := by
  obtain ⟨h,ptr,r,selected,out⟩ := w
  obtain ⟨area,data⟩ := selected.source o
  have g := area.packet data.valid
  have hold : Holding (selectSlot l j) j s := (h.holds o).select
  obtain ⟨en,args⟩ := nonce_entry g hold host
  apply invoke_nonce o h guard ptr en
  intro t ys run
  obtain ⟨back,saved,receipt⟩ := nonce_written g hold out o.linear.unique args en run
  have change := receipt.change.enlarge (challenge_within g.valid j)
  have loan := change.text g (record_inside g.valid j.isLt)
  exact ⟨(change.protected g (inside_table g.valid j.isLt)).queue,
    h.resume back saved.erase loan,r,_,selected,receipt⟩


end Discv5.RequestsResend.RISCV64
