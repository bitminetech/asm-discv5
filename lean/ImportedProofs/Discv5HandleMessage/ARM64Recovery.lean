import ImportedProofs.Discv5HandleMessage.ARM64Departure

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

variable {h : Handler} {v : State} {g : Service (HandlerTrace h)} {e : HandlerTrace h}

theorem Departure.recover (before : Departure code initial t h)
    (o : Origin l code d initial plaintext offset)
    (cert : Certified code t g) (ready : g.entry) (path : g.run e v)
    (exec : ∀ i, v.mem.canExec (sitePC initial.pc i) 4 = true)
    (text : ∀ i, t.mem.canExec (sitePC initial.pc i) 4 = true) :
    let z := joinState initial.pc v h
    g.result e v ∧ g.safe e v ∧ g.isolated e v ∧ g.effects e v ∧
    Replay initial.pc (continuation initial) v (joinTrace initial.pc h) z ∧
    z.mem = v.mem ∧ Restorable code initial z := by
  have image : ImageLoaded initial.pc t.mem :=
    image_preserved o.entry o.begin_run.2.1.image text (fun q hit =>
      before.saved.byte q (o.image q hit))
  obtain ⟨result,safe,isolated,effects,go,_,pc,sp,regs,memory,shield⟩ :=
    after_handler cert ready path before.back o.entry image o.image exec
  exact ⟨result,safe,isolated,effects,go,memory,pc,before.saved.trans ⟨shield⟩,
    sp.trans before.stack,regs.trans before.fixed⟩

theorem service_returns (cert : Certified code t g) (ready : g.entry) :
    g.bound ∧ (∃ e v, g.run e v) ∧
    ∀ e v, g.run e v → OnPing.ARM64.Returned t v := by
  obtain ⟨run,bound⟩ := cert.terminates ready
  exact ⟨bound,run,fun e v path => (cert.check ready e v path).2.2.2.2.1⟩

end Discv5.HandleMessage.ARM64
