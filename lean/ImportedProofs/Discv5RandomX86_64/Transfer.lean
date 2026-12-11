import ImportedProofs.Discv5RandomX86_64.ClampTrace
import ImportedProofs.Discv5RandomX86_64.Repeat
import ImportedProofs.Discv5RandomX86_64.Branches

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (locals privateStack geometry)
open Discv5.Copy.X86_64 (copyBytes readBytes writeBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def copied (s : Cpu) (n : Nat) : Cpu :=
  let regs := {s.regs with
    rdi := s.regs.rdi + BitVec.ofNat 64 n
    rsi := s.regs.rsi + BitVec.ofNat 64 n
    rcx := 0}
  {s with regs := regs, mem := writeBytes s.mem s.regs.rdi (readBytes s.mem s.regs.rsi n)}

def advanced (base : Val) (s : Cpu) : Cpu :=
  run back {copied (clamped s) (chunk s) with rip := base + 160#64}

def transferTrace (base : Val) (s : Cpu) : List Event :=
  clampSites.map (Site.event base) ++
  repeatEvents (base + 158#64) (clamped s).regs.rdi (clamped s).regs.rsi (chunk s) ++
  [(base + 158#64,copyBytes,[])] ++ backs.map (Site.event base)

theorem output_byte_available {base sha d authority orig s consumed}
    (entry : Entry base sha d orig authority)
    (dest : s.regs.get .rbp = (output orig).base + BitVec.ofNat 64 consumed)
    (size : (s.regs.get .r12).toNat + consumed = (output orig).bytes)
    (i : Nat) (fits : i < chunk s) :
    (output orig).Contains (s.regs.get .rbp + BitVec.ofNat 64 i) := by
  rw [dest,BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ entry.outputValid _ (by unfold chunk at fits; omega)

theorem transfer_done {base sha d authority orig s consumed}
    (entry : Entry base sha d orig authority)
    (live : s.ms = none) (forward : s.flags.df = false) (pc : s.rip = base + 135#64)
    (sp : stack s = locals orig) (state : s.regs.get .rbx = orig.regs.get .rdi)
    (dest : s.regs.get .rbp = (output orig).base + BitVec.ofNat 64 consumed)
    (size : (s.regs.get .r12).toNat + consumed = (output orig).bytes)
    (loaded : Loaded base d s.mem) :
    Path base d s (transferTrace base s) (advanced base s) ∧
      Audited (scope base sha orig) (transferTrace base s) ∧
      LoopAt base orig (advanced base s) (consumed + chunk s) := by
  let ready := clamped s
  let n := chunk s
  obtain ⟨setup,setupOwn⟩ := clamp_path entry live forward pc loaded
  obtain ⟨readyLive,readyPC,readyMem,readyDF,readyCount,_,readyDst,readySrc,readySP,readyState,_⟩ :=
    clamped_state s live
  have atRep : ready.rip = base + 158#64 := by rw [show ready.rip = _ from readyPC,pc,BitVec.add_assoc]; rfl
  have readyLoaded : Loaded base d ready.mem := by rwa [readyMem]
  have direction : ready.flags.df = false := readyDF.trans forward
  have inDst (i : Nat) (fits : i < n) :
      (output orig).Contains (ready.regs.rdi + BitVec.ofNat 64 i) := by
    change (output orig).Contains (ready.regs.get .rdi + BitVec.ofNat 64 i)
    rw [readyDst]
    exact output_byte_available entry dest size i fits
  have inSrc (i : Nat) (fits : i < n) :
      (privateStack orig).Contains (ready.regs.rsi + BitVec.ofNat 64 i) := by
    have small : n ≤ 32 := Nat.min_le_right ..
    change (privateStack orig).Contains (ready.regs.get .rsi + BitVec.ofNat 64 i)
    rw [readySrc,sp,BitVec.add_assoc,show 64#64 = BitVec.ofNat 64 64 from rfl,← BitVec.ofNat_add]
    apply (geometry orig entry.stackBelow).localInside.contained
    exact caller_region_contains_offset _ (geometry orig entry.stackBelow).localValid (64+i)
      (by change 64 + i < 152; omega)
  have code (j : Nat) (fits : j < 2) :
      (scope base sha orig).protected (base + 158#64 + BitVec.ofNat 64 j) := by
    apply Or.inl
    apply Or.inl
    rw [BitVec.add_assoc,show 158#64 = BitVec.ofNat 64 158 from rfl,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ entry.programValid (158+j)
      (by change 158 + j < 183; omega)
  obtain ⟨rep,repOwn⟩ := audited_repeat base ready n d (chunk_lt s) readyLoaded readyLive direction
    atRep readyCount
    (fun i hi j hj eq => entry.separate _ (Or.inr (Or.inr (inDst i hi)))
      (Or.inl (eq ▸ caller_region_contains_offset _ entry.programValid j hj)))
    (fun i hi j hj eq => entry.separateStackOutput _
      ⟨eq ▸ inSrc j hj, inDst i hi⟩)
    code (fun j hj => Or.inr (Or.inl (inSrc j hj)))
    (fun j hj => Or.inr (Or.inr (inDst j hj)))
  let repDone := copied ready n
  have repLoaded : Loaded base d repDone.mem :=
    wrapper_still_loaded entry readyLoaded (rep.frame repOwn)
  obtain ⟨repExit,exitOwn⟩ := audited_repeat_exit base d repDone repLoaded readyLive direction atRep rfl code
  obtain ⟨next,nextOwn⟩ := backs_path (s := {repDone with rip := base + 160#64}) entry readyLive direction
    (show ({repDone with rip := base + 160#64} : Cpu).rip = base + 160#64 by rfl) repLoaded
  refine ⟨((setup.append rep).append repExit).append next,
    audited_append (audited_append (audited_append setupOwn repOwn) exitOwn) nextOwn,?_⟩
  have target : canonical ((base + 160#64) - 137#64) = true := by
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact public_pc entry 23 (by decide)
  have native := back_result {repDone with rip := base + 160#64} readyLive target
  unfold advanced
  rw [native]
  refine ⟨readyLive,?_,?_,?_,?_,?_,direction⟩
  · rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  · exact readySP.trans sp
  · exact readyState.trans state
  · change ready.regs.get .rdi + BitVec.ofNat 64 n = _
    rw [readyDst,dest,BitVec.ofNat_add,BitVec.add_assoc]
  · change (ready.regs.get .r12).toNat + (consumed + n) = _
    have remaining := chunk_remaining s live
    change (ready.regs.get .r12).toNat + n = (s.regs.get .r12).toNat at remaining
    omega

end Discv5.Random.X86_64
