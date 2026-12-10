import Proofs.Discv5SetEndpointX86_64StoreReady
import Equal.Discv5StoreBEX86_64

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6000

/-- The native port encoder uses the registered store-be equality. -/
theorem linked_store_call {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s)
    (frame : ∀ a, ¬(stack initial).Contains a → ¬(table initial).Contains a →
      s.mem.read a = initial.mem.read a)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8) :
    ∃ (t : Cpu) (child : List Discv5.StoreBE.X86_64.Observation),
      Replay g initial.rip (continuation initial) s
        ([41,42].map (marked initial.rip) ++
          [.caller ⟨sitePC initial.rip 43,5,none,some (s.regs.rsp-8#64,8)⟩] ++ child.map Event.storeBE) t ∧
      Discv5.StoreBE.X86_64.outputBytes t.mem
        (Discv5.StoreBE.X86_64.output (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip))) =
        Discv5.StoreBE.ethlibEncode s.regs.rsi s.regs.r14.toNat ∧
      t.rip = sitePC initial.rip 43 + 5#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
      child.length ≤ 68 ∧ Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
        (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child := by
  obtain ⟨setup,atCall⟩ := store_setup entry cursor
  have ready := linked_store_ready entry cursor frame sp width
  obtain ⟨t,child,path,result,ret,live,restored,bound,native⟩ :=
    call_store _root_.X86_64.discv5_store_be.equal entry atCall ready
  refine ⟨t,child,?_,?_,ret,live,?_,bound,native⟩
  · simpa [store_setup_registers] using setup.append path
  · simpa [store_setup_registers] using result
  · simpa [store_setup_registers] using restored

theorem store_preserves_table {g : Grants} {initial s t : Cpu}
    {child : List Discv5.StoreBE.X86_64.Observation} (entry : Entry g initial)
    (cursor : Cursor initial.rip 41 s)
    (frame : ∀ a, ¬(stack initial).Contains a → ¬(table initial).Contains a →
      s.mem.read a = initial.mem.read a)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (width : s.regs.r14.toNat ≤ 8)
    (native : Discv5.StoreBE.X86_64.Call (storeBETarget initial.rip)
      (linked (storeSetup initial s) initial.rip 43 (storeBETarget initial.rip)) t child) :
    ∀ a, (table initial).Contains a → t.mem.read a = s.mem.read a := by
  let v := storeSetup initial s
  let u := linked v initial.rip 43 (storeBETarget initial.rip)
  have ready := linked_store_ready entry cursor frame sp width
  have safe := _root_.X86_64.discv5_store_be.equal.memorySafety (storeBETarget initial.rip) u t child ready native
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (store_setup_registers initial s).2.2.2.trans sp
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,vsp]
    bv_decide
  have ptr : u.regs.rdi = initial.regs.rsp-72#64 := by simp [u,linked,v,storeSetup,movePC,Regs.set,sp]
  have uw : u.regs.rdx.toNat ≤ 8 := by simpa [u,linked,v,storeSetup,movePC,Regs.set] using width
  intro a hit
  have noStack : ¬(stack initial).Contains a := fun stackHit =>
    entry.stackApart (table initial) (by simp) a stackHit hit
  have noOut : ¬(Discv5.StoreBE.X86_64.output u).Contains a := by
    intro inside
    rw [store_output_piece usp ptr] at inside
    have parent := Discv5.EntrySet.X86_64.piece_subset (entry.readValid (stack initial) (by simp [readRegions]))
      (off:=88) (n:=u.regs.rdx.toNat) (by change 88+u.regs.rdx.toNat ≤ 160; omega)
      (by change 88 < 160; decide) inside
    exact noStack parent
  rw [safe.2.2.2 a noOut]
  change (v.mem.writeN (v.regs.rsp-8#64) (sitePC initial.rip 43+5#64) 8).read a = s.mem.read a
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · rfl
  · intro i hi same
    exact noStack (same.symm ▸ call_slot_in_stack entry vsp i hi)

end Discv5.SetEndpoint.X86_64
