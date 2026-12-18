import ImportedProofs.Discv5HandleMessage.X86_64Departure

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

variable {h : Handler} {v : Cpu} {g : Service (HandlerTrace h)} {e : HandlerTrace h}

theorem Departure.recover (before : Departure code initial t h)
    (o : Origin auth l code d initial plaintext offset)
    (cert : Certified code t g) (ready : g.entry) (path : g.run e v) :
    let z := joinState initial.rip v h
    g.result e v ∧ g.safe e v ∧ g.isolated e v ∧ g.effects e v ∧
    Replay initial.rip (continuation initial) v (joinTrace initial.rip h) z ∧
    z.mem = v.mem ∧ Restorable code initial z := by
  have image : ImageLoaded initial.rip t.mem :=
    image_preserved o.entry o.begin_run.2.1.image (fun q hit =>
      before.saved.byte q (o.image q hit))
  obtain ⟨result,safe,isolated,effects,go,_,pc,sp,regs,memory,shield⟩ :=
    after_handler cert ready path before.back o.entry image o.image o.exitPC
  rw [before.stack,BitVec.sub_add_cancel] at sp
  exact ⟨result,safe,isolated,effects,go,memory,pc,before.saved.trans ⟨shield⟩,
    sp,regs.trans before.fixed⟩

theorem service_returns (cert : Certified code t g) (ready : g.entry) :
    g.bound ∧ (∃ e v, g.run e v) ∧
    ∀ e v, g.run e v → OnPing.X86_64.Returned t v := by
  obtain ⟨run,bound⟩ := cert.terminates ready
  exact ⟨bound,run,fun e v path => (cert.check ready e v path).2.2.2.2.1⟩

end Discv5.HandleMessage.X86_64
