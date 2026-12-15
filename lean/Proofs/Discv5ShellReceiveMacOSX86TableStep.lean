import Proofs.Discv5ShellReceiveMacOSX86TableSpace

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Binding

variable {stack binder : Val} {exports : String → Val} {m n : Mem}
    {flags : Pending} {i : Image UInt8} {edits : ByteEdits}

theorem Table.frame {keep : Val → Prop}
    (h : Table base stack binder exports (overlay edits m) flags)
    (free : ∀ j ∈ intelImages, Footprint base j (flags j.pointerSlot) keep)
    (same : ∀ a, keep a → n.read a = m.read a) :
    Table base stack binder exports (overlay edits n) flags :=
  h.move free (fun a outside => overlay_read edits (same a outside))

theorem Table.after_call {keep : Val → Prop}
    (h : Table base stack binder exports (overlay edits m) flags)
    (space : TableSpace base stack) (member : i ∈ intelImages)
    (free : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
      Footprint base j pending keep)
    (same : ∀ a, keep a → n.read a = m.read a) :
    let writes := edits ++ bindingWrites base stack (exports i.symbol) i (flags i.pointerSlot)
    Table base stack binder exports (overlay writes n) (clearSlot flags i.pointerSlot) := by
  have updated := h.step space member
  refine Table.frame updated (fun j hj => free j hj _ ?_) same
  intro lazy
  exact ((updated j hj).mapping lazy).lazySlot

end Binding

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return}
    {binder : Val} {edits : ByteEdits} {flags : Pending} {keep : Val → Prop}

theorem Invocation.table (h : Invocation s exports site u arg abi r xs v)
    (table : Binding.Table s.rip (sp s-8) binder exports (Binding.overlay edits u.mem) flags)
    (space : Binding.TableSpace s.rip (sp s-8))
    (code : ∀ w ∈ edits, Binding.CodeApart w.1 s.rip linkedBody.length)
    (stack : ∀ w ∈ edits, Binding.StackApart (sp s-8) op w.1)
    (seventh : flags site.image.pointerSlot = true → Binding.Seventh s.rip (sp s-8) site.image op)
    (link : Binding.Footprint s.rip site.image (flags site.image.pointerSlot) (WordApart (sp s-8)))
    (free : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
      Binding.Footprint s.rip j pending keep)
    (native : ∀ a, keep a → r.memory.read a = u.mem.read a) :
    let i := site.image
    let lazy := flags i.pointerSlot
    let writes := edits ++ Binding.bindingWrites s.rip (sp s-8) (exports i.symbol) i lazy
    SiteLoaded s u exports site binder edits lazy ∧
      Binding.Table s.rip (sp s-8) binder exports (Binding.overlay writes v.mem)
        (clearSlot flags i.pointerSlot) := by
  have bound := (slot_geometry (importSlot site.image site.member)).2.1
  obtain ⟨ins,pos⟩ := import_instruction site.image site.member
  rw [pos,site.offsetPC,ins] at bound
  refine ⟨⟨fun w m => (code w m).slice pc 5 bound,stack,seventh,link,?_⟩,
    table.after_call space site.member free ?_⟩
  · rw [Binding.edited_memory]
    exact table _ site.member
  rw [h.finish]
  exact native

end Timer

end Discv5.ShellReceive.MacOS.X86_64
