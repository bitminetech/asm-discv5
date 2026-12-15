import Proofs.Discv5ShellReceiveMacOSX86DatagramCall

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


theorem LoadedAt.site_loaded (current : LoadedAt s u exports l) (area : LoadArea watch s p)
    (site : Site pc op) :
    SiteLoaded s u exports site l.binder l.writes (l.flags site.image.pointerSlot) := by
  have lazySlot := fun lazy => ((current.table _ site.member).mapping lazy).lazySlot
  have stack : ∀ w ∈ l.writes, Binding.StackApart (sp s-8) op w.1 := by
    intro w m
    have ok := area.data _ (.inl (current.support w m))
    refine ⟨ok.1,fun _ => ?_⟩
    rw [BitVec.sub_add_cancel]
    exact fun j hj => ok.2.1 j (by omega)
  have seventh : l.flags site.image.pointerSlot = true →
      Binding.Seventh s.rip (sp s-8) site.image op := by
    intro lazy _ j hj k hk eq
    rw [BitVec.sub_add_cancel] at eq
    have inSlot : Binding.LoaderByte s.rip (sp s-8)
        (rebaseAddress s.rip site.image.pointerSlot + BitVec.ofNat 64 k) :=
      .inl ⟨_,site.member,lazySlot lazy,k,hk,rfl⟩
    exact (area.data _ (.inl inSlot)).2.1 j (by omega) eq.symm
  have bound := (slot_geometry (importSlot site.image site.member)).2.1
  obtain ⟨ins,pos⟩ := import_instruction site.image site.member
  rw [pos,site.offsetPC,ins] at bound
  refine ⟨fun w m => (area.code _ (current.support w m)).slice pc 5 bound,stack,seventh,
    Footprint.link (area.keep _ site.member _ lazySlot),?_⟩
  rw [Binding.edited_memory]
  exact current.table _ site.member

theorem LoadedAt.support_after (current : LoadedAt s u exports l) (i : Site pc op) :
    Binding.Supported s.rip (sp s-8) (l.advance s exports i.image).writes :=
  current.support.step i.member _ _ (fun lazy => ((current.table _ i.member).mapping lazy).lazySlot)

theorem same_readN {m n : Mem} (h : Binding.SameBytes m n) (addr : Val) (k : Nat) :
    n.readN addr k = m.readN addr k := by
  induction k generalizing addr with
  | zero => rfl
  | succ k ih => rw [Mem.readN,Mem.readN,ih,h addr]

theorem sender_length {edits : ByteEdits} (area : LoadArea watch s p)
    (supported : Binding.Supported s.rip (sp s-8) edits) {m n : Mem}
    (same : Binding.SameBytes (Binding.overlay edits m) n) :
    n.readSize .d (sp s+144) = m.readSize .d (sp s+144) :=
  (same_readN same _ 4).trans (Binding.overlay_away _ _ _ 4
    (fun w m => part_frame (area.data _ (.inl (supported w m))).2.1 144 4 (by decide)))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
