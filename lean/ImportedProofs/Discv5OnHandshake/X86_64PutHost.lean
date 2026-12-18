import ImportedProofs.Discv5OnHandshake.X86_64PutInputs

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout Within)
open OnMessagePacket (local_slice callSP childArea)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut.ExpectedX86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open SessionPut.X86_64 (find_input_registers private_stack_spill find_stack_private wholeStack find_input_word)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

open SessionPut.X86_64 (copyTarget findTarget)
open SessionFind.X86_64 (Authority)

abbrev putPC := SessionPut.X86_64.sitePC

def putGrants (a : Authority) : Copy.X86_64.Grants := ⟨a.exec,a.read,a.write⟩

def copyText (s : Cpu) : Baseline.Region := ⟨copyTarget s.rip,Copy.Image.x86_64.length⟩

structure PutHost (l : Layout) (ret : Word) (s : Cpu) (auth : Authority) (text : Word → Prop) : Prop where
  images : Images s.rip s
  own : ∀ a, ImageByte s.rip a → text a
  executable : ∀ a, text a → auth.exec a
  separate : ∀ a, text a → ¬l.stack.Contains a ∧ ¬l.stateArea.Contains a
  loop : LoopCode s.rip ret
  findCanonical : canonical (findTarget s.rip) = true
  find : SendMessage.X86_64.FindHost l text auth (findInput s)
  findStop : ¬SessionFind.X86_64.CodeRegion (findInput s) ret
  copyCanonical : canonical (copyTarget s.rip) = true
  copyValid : (copyText s).Valid
  copies : ∀ a, (copyText s).Contains a → text a
  copyOutside : ¬(copyText s).Contains ret
  copyReturn : ∀ i ∈ ([33,37] : List SessionPut.X86_64.Site),
    ¬(copyText s).Contains (putPC s.rip i) ∧ auth.exec (putPC s.rip i)
  resume : canonical ret = true
  write : ∀ a, l.stateArea.Contains a → auth.write a

variable {text : Word → Prop} {ret : Word} {auth : Authority}

theorem PutHost.own_at (host : PutHost l ret s auth text) (j : Nat)
    (hj : j < SessionPut.Image.x86_64.length) :
    text (s.rip + BitVec.ofNat 64 j) := host.own _ (.inl ⟨j,hj,rfl⟩)

theorem PutHost.copy_at (host : PutHost l ret s auth text) (j : Nat)
    (hj : j < Copy.Image.x86_64.length) :
    text (copyTarget s.rip + BitVec.ofNat 64 j) :=
  host.own _ (.inr (.inr (.inr ⟨j,hj,rfl⟩)))

theorem PutHost.images_separate (host : PutHost l ret s auth text)
    (st : PutStack l s) (slot : SlotWindows l (selectedAddress s)) : ImagesSeparate s := by
  intro a h
  obtain ⟨sp,out⟩ := host.separate _ (host.own _ h)
  exact ⟨fun bad => sp (st.own _ bad),fun bad => out (slot.full.2 _ bad)⟩

theorem put_reads (v : l.Valid d) (st : PutStack l s) (args : PutArgs l s)
    (data : Cache l i (byteView s.mem)) {a : Word} (h : ReadRegion s a) :
    SendMessage.privateArea l a := by
  obtain ⟨ctx,id,ep,tab⟩ := (lookup_data v st args data).regions v
  have area := put_areas v
  rcases h with (c|n|t|e|sp|link)|whole|w|r|clock
  · exact .inr (.inr (.inl (ctx a c)))
  · exact .inr (.inr (.inl (id a n)))
  · exact .inr (.inl (tab a t))
  · exact .inr (.inr (.inl (ep a e)))
  · exact .inl (st.nested a sp)
  · exact .inl ((find_stack_bounds st).2.2.2.1 a link)
  · exact .inl (st.whole a whole)
  · rw [writeKeyLoan,args.write] at w
    exact .inr (.inr (.inl (area.write.2 a w)))
  · rw [readKeyLoan,args.read] at r
    exact .inr (.inr (.inl (area.read.2 a r)))
  · rw [clockLoan,args.work] at clock
    exact .inr (.inr (.inl (area.clock.2 a clock)))

end Discv5.OnHandshake.X86_64
