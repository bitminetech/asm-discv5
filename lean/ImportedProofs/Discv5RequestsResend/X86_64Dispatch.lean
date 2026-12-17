import ImportedProofs.Discv5RequestsResend.X86_64Branch
namespace Discv5.RequestsResend.X86_64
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem Holding.select (h : Holding l j s) : Holding (selectSlot l j) j s :=
  ⟨h.arch,h.sp,h.work,h.slot,h.live,h.df⟩

theorem Holding.erase (h : Holding (selectSlot l j) j s) : Holding l j s :=
  ⟨h.arch,h.sp,h.work,h.slot,h.live,h.df⟩

theorem format_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.ready j) s) (guard : Guard initial s)
    (host : RequestMessage.X86_64.DispatchMapping auth (messageCall initial.rip s) code) :
    Total (Step c) (Audit auth c) (.message j) s (Inv l i a code initial (.formatted j)) := by
  obtain ⟨h,selected⟩ := w
  obtain ⟨g,data⟩ := selected.source o
  have hold : Holding (selectSlot l j) j s := (h.holds o).select
  obtain ⟨en,atCall⟩ := format_entry g hold data host
  apply invoke_message o h guard atCall en
  intro t ys run
  obtain ⟨back,saved,payload,stable,loan⟩ := format_return g hold data en run
  exact ⟨stable.actions,h.resume back saved.erase loan,payload,_,selected,stable,loan⟩

theorem send_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.formatted j) s) (guard : Guard initial s)
    (dest : (c j).base = childPC initial.rip .send) (stop : (c j).stop = (sitePC initial.rip 35))
    (host : ∃ v : (selectSlot l j).Valid ((issue l (byteView initial.mem) a i j).input),
      SendMessage.X86_64.ReplyHost v (c j) (sendCall initial.rip s)) :
    Total (Step c) (Audit auth c) (.send j) s (Inv l i a code initial (.sent j)) := by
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

theorem nonce_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.sent j) s) (guard : Guard initial s)
    (host : CopyMapping auth (nonceCall initial.rip s) code) :
    Total (Step c) (Audit auth c) (.nonce j) s (Inv l i a code initial (.stored j)) := by
  obtain ⟨h,ptr,r,selected,out⟩ := w
  obtain ⟨area,data⟩ := selected.source o
  have g := area.packet data.valid
  have hold : Holding (selectSlot l j) j s := (h.holds o).select
  obtain ⟨en,args⟩ := nonce_entry g hold ptr host
  apply invoke_nonce o h guard ptr en
  intro t ys run
  obtain ⟨back,saved,receipt⟩ := nonce_written g hold out args en run
  have change := receipt.change.enlarge (challenge_within g.valid j)
  have loan := change.text g (record_inside g.valid j.isLt)
  exact ⟨(change.protected g (inside_table g.valid j.isLt)).queue,
    h.resume back saved.erase loan,r,_,selected,receipt⟩


end Discv5.RequestsResend.X86_64
