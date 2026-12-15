import Proofs.Discv5ShellReceiveMacOSX86SafeImport
import Proofs.Discv5ShellReceiveMacOSX86LoaderBytes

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

structure Loader where
  binder : Val
  writes : ByteEdits
  flags : Pending

def Loader.advance (l : Loader) (s : Cpu) (exports : String → Val) (i : Image UInt8) : Loader :=
  ⟨l.binder,l.writes ++ Binding.bindingWrites s.rip (sp s-8) (exports i.symbol)
    i (l.flags i.pointerSlot),clearSlot l.flags i.pointerSlot⟩

structure LoadedAt (s u : Cpu) (exports : String → Val) (l : Loader) : Prop where
  table : Binding.Table s.rip (sp s-8) l.binder exports (Binding.overlay l.writes u.mem) l.flags
  support : Binding.Supported s.rip (sp s-8) l.writes

structure LoadArea (watch : Val → Prop) (s : Cpu) (p : ProcessView) : Prop where
  stack : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint s.rip j pending (Binding.Clear (sp s-8))
  keep : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint s.rip j pending (Outside s p)
  guardCode : ∀ a, watch a → Binding.CodeApart a s.rip linkedBody.length
  routes : ImportSeparation watch s.rip (sp s-8)
  code : ∀ a, Binding.LoaderByte s.rip (sp s-8) a → Binding.CodeApart a s.rip linkedBody.length
  data : ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) →
    WordApart (sp s-8) a ∧ ApartBytes (sp s) a 216 ∧ ApartBytes p.errnoAddress a 4

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

theorem LoadedAt.frame (h : LoadedAt s u exports l) (area : LoadArea watch s p)
    (mem : Preserves s p u.mem v.mem) : LoadedAt s v exports l := by
  refine ⟨h.table.frame ?_ mem,h.support⟩
  exact fun j m => area.keep j m _ (fun lazy => ((h.table j m).mapping lazy).lazySlot)

theorem LoadedAt.same (h : LoadedAt s u exports l) (mem : v.mem = u.mem) : LoadedAt s v exports l := by
  refine ⟨?_,h.support⟩
  rw [mem]
  exact h.table

theorem Footprint.link {i : Image UInt8} {pending : Bool}
    (h : Binding.Footprint s.rip i pending (Outside s p)) :
    Binding.Footprint s.rip i pending (WordApart (sp s-8)) :=
  ⟨fun j hj => (h.stub j hj).link,fun j hj => (h.pointer j hj).link,
    fun lazy a bs ins site k hk => (h.code lazy a bs ins site k hk).link,
    fun lazy j hj => (h.binderSlot lazy j hj).link⟩

theorem Invocation.loaded (h : Invocation s exports site u arg abi r xs v)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p)
    (native : Preserves s p u.mem r.memory) :
    SiteLoaded s u exports site l.binder l.writes (l.flags site.image.pointerSlot) ∧
      LoadedAt s v exports (l.advance s exports site.image) := by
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
  obtain ⟨grant,nextTable⟩ := h.table current.table (Binding.table_space _ _ area.stack)
    (fun w m => area.code _ (current.support w m)) stack seventh
    (Footprint.link (area.keep _ site.member _ lazySlot)) area.keep native
  exact ⟨grant,nextTable,current.support.step site.member _ _ lazySlot⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
