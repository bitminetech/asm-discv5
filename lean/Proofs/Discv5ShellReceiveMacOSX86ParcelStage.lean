import Proofs.Discv5ShellReceiveMacOSX86TailStage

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


open Cleanup (Point Code loadPointer loadDescriptor load_pointer load_descriptor descriptor descriptor_low)
variable {q : Queue} {bitmap : Val}

/-- The parcel stays in the interrupted frame even if libSystem supplies
a different stack for the callback. -/
def ParcelReads (watch : Val → Prop) (s u : Cpu) :=
  ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) →
    ApartBytes (u.regs.rdi+48) a 8 ∧ ApartBytes u.regs.rdi a 4

theorem parcel_frame (area : LoadArea watch s p) (arg : u.regs.rdi = sp s+160) :
    ParcelReads watch s u := by
  intro addr m
  have frame := (area.data _ m).2.1
  rw [arg,BitVec.add_assoc]
  exact ⟨part_frame frame 208 8 (by decide),part_frame frame 160 4 (by decide)⟩

theorem parcel_stage (h : Point s.rip exports u 916) (a : Code s.rip (continuation s))
    (arg : ParcelReads watch s u) (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    Stage watch s exports u (loadDescriptor (loadPointer u)) l l 2 [] := by
  have x := h.retire a 188 (by decide +kernel)
    ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 48}),4⟩ (by decide +kernel)
  rw [load_pointer u h.live] at x
  have p : Point s.rip exports (loadPointer u) 920 := by
    refine ⟨h.live,h.image,h.imports,?_⟩
    change u.rip+4 = _
    rw [h.site,BitVec.add_assoc];rfl
  have y := p.retire a 189 (by decide +kernel)
    ⟨.mov .d (.reg .rdi) (.mem {base := some .rdi}),2⟩ (by decide +kernel)
  rw [load_descriptor _ p.live] at y
  apply Stage.segment (x.append y) current (current.same rfl) area
  intro addr m o ho
  simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at ho
  change DataApart addr _
  rcases ho with rfl | rfl <;>
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,loadPointer]
  · exact DataApart.load (arg _ m).1
  · exact DataApart.load (arg _ m).2

theorem clean_route (h : Point s.rip exports u 922) (run : Segment s.rip (continuation s) u xs v)
    (len : xs.length = 2) : Silent xs := by
  have test : instruction 190 = ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ := by decide +kernel
  have jump : instruction 191 = ⟨.jcc .e 10,2⟩ := by decide +kernel
  have next : (step (instruction 190) u).rip = pcAt s.rip 191 := by
    rw [test,test_retired _ _ _ _ h.live]
    change u.rip + 3 = s.rip + 925
    rw [h.site,BitVec.add_assoc];rfl
  rw [run.two 190 191 h.site next len,test,jump]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem dispatch_stage (h : Point s.rip exports u 916) (a : Code s.rip (continuation s))
    (ptr : u.mem.readSize .q (u.regs.rdi+48) = bitmap)
    (fd : u.mem.readSize .d u.regs.rdi = q.fd.toBitVec)
    (arg : ParcelReads watch s u) (current : LoadedAt s u exports l) (area : LoadArea watch s p) :
    ∃ tr v, tr.length = 4 ∧ Segment s.rip (continuation s) u tr v ∧
      Point s.rip exports v (if bitmap = 0 then 937 else 927) ∧
      Cleanup.Saved u v ∧ v.regs.rsp = u.regs.rsp ∧ v.mem = u.mem ∧ v.regs.rax = bitmap ∧
      descriptor v = q.fd.toUInt32 ∧ Stage watch s exports u v l l 4 [] := by
  obtain ⟨pre,k,body,point,kept,sptr,mem,val,fdarg⟩ := Cleanup.parcel h a
  obtain ⟨tail,v,n,branch,post,saved,regs,same⟩ := Cleanup.route point a
  have first := parcel_stage h a arg current area
  have last := Stage.silent branch first.loaded area same n (clean_route point branch n)
  rw [val,ptr] at post
  exact ⟨_,v,by simp [k,n],body.append branch,post,kept.trans saved,
    by rw [regs,sptr],same.trans mem,by rw [regs,val,ptr],
    by rw [descriptor,regs,fdarg,fd,descriptor_low];rfl,first.append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
