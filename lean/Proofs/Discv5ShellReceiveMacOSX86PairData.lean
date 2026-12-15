import Proofs.Discv5ShellReceiveMacOSX86RegistrationStage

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

def SocketArea (watch : Val → Prop) (s : Cpu) :=
  ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) → WordApart s.regs.rdi a

theorem pair_store_stage {old : CancelState} {q : Queue} (a : Layout s p)
    (h : At s exports u 334) (held : Held s p old q 0 u.mem)
    (run : Segment s.rip (continuation s) u xs v) (len : xs.length = 4)
    (mem : v.mem = pairRecord s u.mem)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p) (socket : SocketArea watch s) :
    Stage watch s exports u v l l 4 [] := by
  have delta : Preserves s p u.mem v.mem := by rw [mem];exact (pair_frame a held).1
  rw [← len]
  apply Stage.segment run current (current.frame area delta) area
  have d1 : instruction 61 = instruction 136 := by decide +kernel
  have d2 : instruction 62 = instruction 137 := by decide +kernel
  have d3 : instruction 63 = instruction 138 := by decide +kernel
  have d4 : instruction 64 = ⟨.mov .d (.mem (atStack 164)) (.imm 1),11⟩ := by decide +kernel
  obtain ⟨xs,rfl,n,tail⟩ := run.uncons 61 h.site (n := 3) len
  rw [d1,(poll_setup_execution u h.live).1] at tail
  have pos : (pollLoaded u).rip = pcAt s.rip 62 := by
    change u.rip + 2 = s.rip + 336
    rw [h.site,BitVec.add_assoc];rfl
  obtain ⟨ys,rfl,k,back⟩ := tail.uncons 62 pos (n := 2) n
  rw [d2,(poll_setup_execution (pollLoaded u) h.live).2.1] at back
  have next : (pollFD (pollLoaded u)).rip = pcAt s.rip 63 := by
    change (pollLoaded u).rip + 7 = s.rip + 343
    rw [pos,pcAt,BitVec.add_assoc];rfl
  have last : (step (instruction 63) (pollFD (pollLoaded u))).rip = pcAt s.rip 64 := by
    rw [d3,(poll_setup_execution (pollFD (pollLoaded u)) h.live).2.2.1]
    change (pollFD (pollLoaded u)).rip + 11 = s.rip + 354
    rw [next,pcAt,BitVec.add_assoc];rfl
  rw [back.two 63 64 next last k,d3,(poll_setup_execution (pollFD (pollLoaded u)) h.live).2.2.1,d4]
  have read : instruction 61 = ⟨.mov .d (.reg .rax) (.mem {base := some .rbx}),2⟩ := by decide +kernel
  have store : instruction 62 = ⟨.mov .d (.mem (atStack 152)) (.reg .rax),7⟩ := by decide +kernel
  have flags : instruction 138 = ⟨.mov .d (.mem (atStack 156)) (.imm 1),11⟩ := by decide +kernel
  rw [read,store,flags]
  intro addr allowed o m
  have f : ApartBytes u.regs.rsp addr 216 := by rw [h.stack];exact (area.data _ allowed).2.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  all_goals
    change DataApart addr _
    simp [observe,atStack,Ea.addr,Ea.offset,Regs.get,h.socket,Size.bytes,pollLoaded,pollFD,pollFlags,Regs.set]
  · exact DataApart.load (fun j hj => socket addr allowed j (by omega))
  · exact DataApart.store (part_frame f 152 4 (by decide))
  · exact DataApart.store (part_frame f 156 4 (by decide))
  · exact DataApart.store (part_frame f 164 4 (by decide))

theorem pair_silent (h : At s exports u 365)
    (run : Segment s.rip (continuation s) u xs v) (len : xs.length = 3) : Silent xs := by
  obtain ⟨tail,rfl,count,back⟩ := run.uncons 65 h.site (n := 2) len
  have lea : instruction 65 = ⟨.lea .q .rdi (atStack 152),8⟩ := by decide +kernel
  have cnt : instruction 66 = ⟨.mov .d (.reg .rsi) (.imm 2),5⟩ := by decide +kernel
  have wait : instruction 67 = ⟨.mov .d (.reg .rdx) (.imm 0xffffffff),5⟩ := by decide +kernel
  rw [lea,stack_address _ _ _ _ h.live] at back
  have pos : (pollPointer u).rip = pcAt s.rip 66 := by
    change u.rip + 8 = s.rip + 373
    rw [h.site,BitVec.add_assoc];rfl
  have next : (step (instruction 66) (pollPointer u)).rip = pcAt s.rip 67 := by
    rw [cnt,argument_immediate32 _ _ _ _ (show (pollPointer u).ms = none from h.live)]
    change (pollPointer u).rip + 5 = s.rip + 378
    rw [pos,pcAt,BitVec.add_assoc];rfl
  rw [back.two 66 67 pos next count,lea,cnt,wait]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
