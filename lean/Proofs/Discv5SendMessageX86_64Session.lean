import Proofs.Discv5SendMessageX86_64Buffers

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def incremented (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with regs := s.regs.set r (s.regs.get r + 1#64), flags := Flags.inc .q (s.regs.get r) s.flags, rip := pc}

theorem Cursor.incAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (cursor : Cursor initial i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.un .inc .q (.reg r),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [event initial.rip i]
      (incremented s r (sitePC initial.rip j)) := by
  apply cursor.instruction entry
  · rw [op, step_inc_reg .q r cursor.live, cursor.pc, site_add _ i j _ edge]
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [incremented, Cpu.getReg, Value.writeView_q, Flags.addResult, Value.trunc, Size.mask, mask]
  · unfold event
    rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

def sequenceTrace (base slot : Address) : List Access :=
  [⟨sitePC base 28,5,some ((slot+104),8),none⟩,event base 29,
   ⟨sitePC base 30,5,none,some ((slot+104),8)⟩]

def sequenceUpdate (base slot n : Address) (s : Cpu) :=
  let a := movePC s .rsi n (sitePC base 29)
  let b := incremented a .rsi (sitePC base 30)
  putWord b (sitePC base 31) (slot+104) (n+1#64)

theorem sequence_run {initial s : Cpu} {slot n : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 28 s) (session : s.regs.r12 = slot)
    (data : s.mem.readSize .q (slot+104) = n)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((slot+104) + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (sequenceTrace initial.rip slot) (sequenceUpdate initial.rip slot n s) ∧
    Cursor initial 31 (sequenceUpdate initial.rip slot n s) := by
  let a := movePC s .rsi n (sitePC initial.rip 29)
  let b := incremented a .rsi (sitePC initial.rip 30)
  have addr : (relative .r12 104).addr s (s.rip + BitVec.ofNat 64 5) = (slot+104) := by
    simp [relative,Ea.addr,Ea.offset,Regs.get,session]
  have load := cursor.loadAt (j := 29) entry .rsi (relative .r12 104) 5 rfl rfl rfl
  dsimp only at load
  rw [addr,data] at load
  obtain ⟨ra,ca⟩ := load
  change Cursor initial 29 a at ca
  have rb := ca.incAt (j := 30) entry .rsi 3 rfl rfl
  have cb : Cursor initial 30 b := ⟨rfl,ca.live,ca.image⟩
  obtain ⟨rc,cc⟩ := cb.store (j := 31) entry .r12 104 (slot+104) (n+1#64) 5
    (congrArg (·+104#64) session) (.inr ⟨.rsi,rfl,rfl⟩) rfl sep
  exact ⟨ra.append (rb.append rc),cc⟩

def stampTrace (base slot work : Address) : List Access :=
  [⟨sitePC base 31,4,some ((work+24),8),none⟩,event base 32,
   ⟨sitePC base 33,5,none,some ((slot+64),8)⟩]

def stampUpdate (base slot n : Address) (s : Cpu) :=
  let a := movePC s .rax n (sitePC base 32)
  let b := incremented a .rax (sitePC base 33)
  putWord b (sitePC base 34) (slot+64) (n+1#64)

theorem stamp_run {initial s : Cpu} {slot work n : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 31 s) (session : s.regs.r12 = slot)
    (scratch : s.regs.r15 = work)
    (data : s.mem.readSize .q (work+24) = n)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((slot+64) + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (stampTrace initial.rip slot work) (stampUpdate initial.rip slot n s) ∧
    Cursor initial 34 (stampUpdate initial.rip slot n s) := by
  let a := movePC s .rax n (sitePC initial.rip 32)
  let b := incremented a .rax (sitePC initial.rip 33)
  have addr : (relative .r15 24).addr s (s.rip + BitVec.ofNat 64 4) = (work+24) := by
    simp [relative,Ea.addr,Ea.offset,Regs.get,scratch]
  have load := cursor.loadAt (j := 32) entry .rax (relative .r15 24) 4 rfl rfl rfl
  dsimp only at load
  rw [addr,data] at load
  obtain ⟨ra,ca⟩ := load
  change Cursor initial 32 a at ca
  have rb := ca.incAt (j := 33) entry .rax 3 rfl rfl
  have cb : Cursor initial 33 b := ⟨rfl,ca.live,ca.image⟩
  obtain ⟨rc,cc⟩ := cb.store (j := 34) entry .r12 64 (slot+64) (n+1#64) 5
    (congrArg (·+64#64) session) (.inr ⟨.rax,rfl,rfl⟩) rfl sep
  exact ⟨ra.append (rb.append rc),cc⟩

end Discv5.SendMessage.X86_64
