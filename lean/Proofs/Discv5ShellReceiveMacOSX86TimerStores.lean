import Proofs.Discv5ShellReceiveMacOSX86Callable

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}


structure Delta (s : Cpu) (p : ProcessView) (m n : Mem) : Prop where
  outside : Preserves s p m n
  queue : QueueFrame s p m n

theorem Delta.refl (s : Cpu) (p : ProcessView) (m : Mem) : Delta s p m m :=
  ⟨Preserves.refl _ _ _,QueueFrame.refl _ _ _⟩

theorem Delta.store (d : Delta s process m n) (a : Layout s process)
    (pos : Nat) (sz : Size) (v : Val) (fit : pos+sz.bytes ≤ 160) :
    Delta s process m (n.writeSize sz (sp s+BitVec.ofNat 64 pos) v) :=
  ⟨d.outside.localWrite pos sz v (by omega),d.queue.localWrite a pos sz v fit⟩

theorem Delta.push (d : Delta s process m n) (a : Layout s process) (pc : Nat) :
    Delta s process m (pushed s pc n) :=
  ⟨d.outside.call _,d.queue.push a pc⟩

theorem Delta.errno (d : Delta s process m n) (a : Layout s process) (err : UInt32) :
    Delta s process m (setErrno process n err) :=
  ⟨d.outside.errno err,d.queue.errno a err⟩

theorem timer_frame (a : Layout s process) (m : Mem) (tick : Val) :
    Delta s process m (timerRecord m (sp s) tick) := by
  have start := Delta.refl s process m
  have d1 := start.store a 16 .q 1 (by decide)
  have d2 := d1.store a 24 .w 65529 (by decide)
  have d3 := d2.store a 26 .w 81 (by decide)
  have d4 := d3.store a 28 .d 392 (by decide)
  have d5 := d4.store a 32 .q tick (by decide)
  have d6 := d5.store a 40 .q 0 (by decide)
  have d7 := d6.store a 48 .q 0 (by decide)
  have d8 := d7.store a 56 .q 0 (by decide)
  exact d8

theorem write_block (a : Layout s process) (h : At s exports u 199) :
    Block s.rip u timerWrites 39 := by
  have offsets : ∀ i : Fin timerWrites.length,
      offset ⟨39+i.val,by have : i.val < 8 := i.isLt;omega⟩ =
        ([199,208,215,222,230,235,244,253] : List Nat)[i.val]! := by decide +kernel
  have start := Delta.refl s process u.mem
  have d1 := start.store a 16 .q 1 (by decide)
  have d2 := d1.store a 24 .w 65529 (by decide)
  have d3 := d2.store a 26 .w 81 (by decide)
  have d4 := d3.store a 28 .d 392 (by decide)
  have d5 := d4.store a 32 .q u.regs.r15 (by decide)
  have d6 := d5.store a 40 .q 0 (by decide)
  have d7 := d6.store a 48 .q 0 (by decide)
  have image {mem : Mem} (delta : Delta s process u.mem mem) :=
    (h.stable.preserved a.protectedArea delta.outside).image
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  have pos : u.rip = s.rip + 199 := h.site
  have stack : u.regs.rsp = sp s := h.stack
  have each (i : Fin timerWrites.length) :
      let v := prefixState u timerWrites i.val
      v.ms = none ∧ loaded v.mem s.rip linkedBody ∧ v.rip =
        pcAt s.rip ⟨39+i.val,by have : i.val < 8 := i.isLt;omega⟩ := by
    dsimp only [pcAt]
    rw [offsets]
    rcases i with ⟨n, fit⟩
    change n < 8 at fit
    have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases slots with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨h.live,h.stable.image,h.site⟩
    all_goals
      simp only [prefixState,timerWrites,← List.map_take,run_stack_writes _ _ h.live,
        timerFields,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil,
        StackWrite.effect,StackWrite.value,Sum.elim,id_eq,Regs.get,full]
      simp [pos,stack,h.live,BitVec.add_assoc]
    · exact image d1
    · exact image d2
    · exact image d3
    · exact image d4
    · exact image d5
    · exact image d6
    · exact image d7
  exact ⟨by decide,by decide +kernel,fun i => (each i).1,fun i => (each i).2.1,fun i => (each i).2.2⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
