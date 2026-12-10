import Proofs.Discv5SessionPutX86_64Calls
import Proofs.Discv5BucketX86_64Prologue

namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister spillAddress spills spill_one_less push_effect)
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 offsets[n]!}

def prologueEvent (s : Cpu) (n : Nat) : Access :=
  ⟨s.rip + BitVec.ofNat 64 offsets[n]!, if n < 2 then 1 else 2, none,
    some (spillAddress s (n + 1), 8)⟩

def prologueTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => prologueTrace s n ++ [prologueEvent s n]

theorem prologue_inst (n : Nat) (fit : n < 6) :
    instructions[n]! = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    offsets[n]! + (if n < 2 then 1 else 2) = offsets[n + 1]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem push_step {stop : Address} {s : Cpu} (live : s.ms = none) (n : Nat) (fit : n < 6)
    (loaded : ImageLoaded s.rip (afterPush s n).mem)
    (away : (afterPush s n).rip ≠ stop) :
    Replay s.rip stop (afterPush s n) [prologueEvent s n] (afterPush s (n + 1)) := by
  let i : Site := ⟨n, by omega⟩
  have running : (afterPush s n).ms = none := live
  obtain ⟨instruction, offset⟩ := prologue_inst n fit
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have executed : step instructions[i.val]! (afterPush s n) = afterPush s (n + 1) := by
    change step instructions[n]! _ = _
    rw [instruction, push_effect _ _ _ running, readReg]
    have nextPC : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        (afterPush s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 offsets[n]! + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        s.rip + BitVec.ofNat 64 offsets[n + 1]!
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextPC]
    change { (afterPush s n) with
      regs := { (afterPush s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have fetched := fetch_site s.rip (afterPush s n) i loaded rfl
  have one : Replay s.rip stop (afterPush s n)
      [observe (afterPush s n) instructions[n]!] (afterPush s (n + 1)) := by
    rw [← executed]
    exact .next running away fetched (.done _)
  rw [instruction] at one
  change Replay s.rip stop (afterPush s n)
    [⟨(afterPush s n).rip, if n < 2 then 1 else 2, none, some (spillAddress s n - 8#64, 8)⟩] (afterPush s (n + 1)) at one
  rwa [spill_one_less] at one

theorem pushes {stop : Address} {s : Cpu} (live : s.ms = none) (n : Nat) (fit : n ≤ 6)
    (loaded : ∀ j < n, ImageLoaded s.rip (afterPush s j).mem)
    (away : ∀ j < n, (afterPush s j).rip ≠ stop) :
    Replay s.rip stop s (prologueTrace s n) (afterPush s n) := by
  induction n with
  | zero =>
    have same : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n ih =>
    exact (ih (by omega) (fun j h => loaded j (by omega)) (fun j h => away j (by omega))).append
      (push_step live n (by omega) (loaded n (by omega)) (away n (by omega)))


theorem spills_code (s : Cpu) (n : Nat) (fit : n ≤ 6)
    (apart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j)
    {i : Nat} (inside : i < Image.x86_64.length) :
    (spills s n).read (s.rip + BitVec.ofNat 64 i) = s.mem.read (s.rip + BitVec.ofNat 64 i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [Discv5.Bucket.X86_64.writeN_outside, ih (by omega)]
    intro j hj
    exact apart n (by omega) j hj i inside

theorem afterPush_image (s : Cpu) (n : Nat) (fit : n ≤ 6)
    (loaded : ImageLoaded s.rip s.mem)
    (apart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j) :
    ImageLoaded s.rip (afterPush s n).mem := by
  change memoryImage s.rip (spills s n) = Image.x86_64
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  rw [spills_code s n fit apart (List.mem_range.mp member)]


structure Cursor (base : Address) (site : Site) (s : Cpu) : Prop where
  here : s.rip = sitePC base site
  live : s.ms = none
  loaded : ImageLoaded base s.mem

theorem move_at {base stop : Address} {s : Cpu} {i j : Site}
    (cursor : Cursor base i s) (away : s.rip ≠ stop) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := {s with regs := s.regs.set dst (s.regs.get src), rip := sitePC base j}
    Replay base stop s [⟨s.rip, len, none, none⟩] t ∧ Cursor base j t := by
  dsimp only
  have effect : step ⟨.mov .q (.reg dst) (.reg src), len⟩ s =
      {s with regs := s.regs.set dst (s.regs.get src), rip := sitePC base j} := by
    rw [step_mov_reg_reg .q dst src cursor.live, cursor.here]
    simp [Cpu.getReg, Value.writeView_q, Value.trunc_q, sitePC, BitVec.add_assoc, next]
    simpa using next
  have fetched := fetch_site base s i cursor.loaded cursor.here
  rw [op] at fetched
  constructor
  · have observed : observe s ⟨.mov .q (.reg dst) (.reg src), len⟩ = ⟨s.rip, len, none, none⟩ := rfl
    rw [← observed, ← effect]
    exact .next cursor.live away fetched (.done _)
  · exact ⟨rfl, cursor.live, cursor.loaded⟩

theorem subtract_stack_at {base stop : Address} {s : Cpu}
    (cursor : Cursor base (6 : Site) s) (away : s.rip ≠ stop) :
    let t := {s with
      regs := s.regs.set .rsp (s.regs.rsp - 8#64)
      flags := Flags.sub .q s.regs.rsp 8#64 s.flags
      rip := sitePC base (7 : Site)}
    Replay base stop s [⟨s.rip, 4, none, none⟩] t ∧ Cursor base (7 : Site) t := by
  dsimp only
  have effect : step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ s =
      {s with
        regs := s.regs.set .rsp (s.regs.rsp - 8#64)
        flags := Flags.sub .q s.regs.rsp 8#64 s.flags
        rip := sitePC base (7 : Site)} := by
    rw [step_sub_reg_imm .q .rsp 8 cursor.live, cursor.here]
    simp [Cpu.getReg, Regs.get, Value.writeView_q, Flags.subResult, Value.trunc_q,
      sitePC, offsets, BitVec.add_assoc]
    decide +kernel
  have op : instructionAt (6 : Site) = ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ := by decide +kernel
  have fetched := fetch_site base s 6 cursor.loaded cursor.here
  rw [op] at fetched
  constructor
  · have observed : observe s ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ = ⟨s.rip, 4, none, none⟩ := rfl
    rw [← observed, ← effect]
    exact .next cursor.live away fetched (.done _)
  · exact ⟨rfl, cursor.live, cursor.loaded⟩



def prepared (base : Address) (s : Cpu) : Cpu :=
  let s7 : Cpu := {s with
    regs := s.regs.set .rsp (s.regs.rsp - 8#64)
    flags := Flags.sub .q s.regs.rsp 8#64 s.flags
    rip := sitePC base (7 : Site)}
  let s8 : Cpu := {s7 with regs := s7.regs.set .r15 (s7.regs.get .rdi), rip := sitePC base (8 : Site)}
  let s9 : Cpu := {s8 with regs := s8.regs.set .rbx (s8.regs.get .rsi), rip := sitePC base (9 : Site)}
  let s10 : Cpu := {s9 with regs := s9.regs.set .rbp (s9.regs.get .rdx), rip := sitePC base (10 : Site)}
  let s11 : Cpu := {s10 with regs := s10.regs.set .r12 (s10.regs.get .rcx), rip := sitePC base (11 : Site)}
  {s11 with regs := s11.regs.set .r13 (s11.regs.get .r8), rip := sitePC base (12 : Site)}

theorem prepare_find {base stop : Address} {s : Cpu} (cursor : Cursor base (6 : Site) s)
    (away : ∀ i : Site, sitePC base i ≠ stop) :
    ∃ t events, Replay base stop s events t ∧ Cursor base (12 : Site) t ∧ t = prepared base s ∧
      t.regs.rsp = s.regs.rsp - 8#64 ∧ t.regs.r15 = s.regs.rdi ∧
      t.regs.rbx = s.regs.rsi ∧ t.regs.rbp = s.regs.rdx ∧
      t.regs.r12 = s.regs.rcx ∧ t.regs.r13 = s.regs.r8 ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rdx = s.regs.rdx ∧
      t.regs.rcx = s.regs.rcx ∧ t.regs.r8 = s.regs.r8 ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem := by
  let s7 : Cpu := {s with
    regs := s.regs.set .rsp (s.regs.rsp - 8#64)
    flags := Flags.sub .q s.regs.rsp 8#64 s.flags
    rip := sitePC base (7 : Site)}
  let s8 : Cpu := {s7 with regs := s7.regs.set .r15 (s7.regs.get .rdi), rip := sitePC base (8 : Site)}
  let s9 : Cpu := {s8 with regs := s8.regs.set .rbx (s8.regs.get .rsi), rip := sitePC base (9 : Site)}
  let s10 : Cpu := {s9 with regs := s9.regs.set .rbp (s9.regs.get .rdx), rip := sitePC base (10 : Site)}
  let s11 : Cpu := {s10 with regs := s10.regs.set .r12 (s10.regs.get .rcx), rip := sitePC base (11 : Site)}
  let s12 : Cpu := {s11 with regs := s11.regs.set .r13 (s11.regs.get .r8), rip := sitePC base (12 : Site)}
  have h0 := subtract_stack_at cursor (by rw [cursor.here]; exact away 6)
  change Replay base stop s _ s7 ∧ Cursor base 7 s7 at h0
  have h1 := move_at (j := 8) h0.2 (by rw [h0.2.here]; exact away 7) .r15 .rdi 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s7 _ s8 ∧ Cursor base 8 s8 at h1
  have h2 := move_at (j := 9) h1.2 (by rw [h1.2.here]; exact away 8) .rbx .rsi 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s8 _ s9 ∧ Cursor base 9 s9 at h2
  have h3 := move_at (j := 10) h2.2 (by rw [h2.2.here]; exact away 9) .rbp .rdx 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s9 _ s10 ∧ Cursor base 10 s10 at h3
  have h4 := move_at (j := 11) h3.2 (by rw [h3.2.here]; exact away 10) .r12 .rcx 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s10 _ s11 ∧ Cursor base 11 s11 at h4
  have h5 := move_at (j := 12) h4.2 (by rw [h4.2.here]; exact away 11) .r13 .r8 3 (by decide +kernel) (by decide +kernel)
  change Replay base stop s11 _ s12 ∧ Cursor base 12 s12 at h5
  refine ⟨s12, _, ((((h0.1.append h1.1).append h2.1).append h3.1).append h4.1).append h5.1, h5.2, rfl, ?_⟩
  simp [s12, s11, s10, s9, s8, s7, Regs.get, Regs.set, Flags.sub, Flags.fromResult]


def enteredFind (base : Address) (s : Cpu) : Cpu :=
  {s with
    mem := s.mem.writeSize .q (s.regs.rsp - 8#64) (sitePC base (13 : Site))
    regs := s.regs.set .rsp (s.regs.rsp - 8#64)
    rip := findTarget base}

theorem enter_find {base stop : Address} {s : Cpu}
    (cursor : Cursor base (12 : Site) s) (away : s.rip ≠ stop)
    (targetCanonical : canonical (findTarget base) = true) :
    Replay base stop s [⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩] (enteredFind base s) := by
  have target : s.rip + 5#64 + (-162#64) = findTarget base := by
    rw [cursor.here]
    simpa only [sitePC, offsets] using find_call_target base
  have resume : s.rip + 5#64 = sitePC base (13 : Site) := by
    rw [cursor.here]
    simp only [sitePC, offsets, BitVec.add_assoc]
    rfl
  have can : canonical (s.rip + 5#64 + (-162#64)) = true := by rw [target]; exact targetCanonical
  have effect : step ⟨.call (.rel (-162)), 5⟩ s = enteredFind base s := by
    change step ⟨.call (.rel (-162#64)), 5⟩ s = _
    rw [step_call_rel (-162#64) cursor.live (len := 5) can, target, resume]
    rfl
  have op : instructionAt (12 : Site) = ⟨.call (.rel (-162)), 5⟩ := by decide +kernel
  have fetched := fetch_site base s 12 cursor.loaded cursor.here
  rw [op] at fetched
  have seen : observe s ⟨.call (.rel (-162)), 5⟩ = ⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ := rfl
  rw [← seen, ← effect]
  exact .next cursor.live away fetched (.done _)


theorem reaches_find {stop : Address} {s : Cpu} (live : s.ms = none)
    (loaded : ImageLoaded s.rip s.mem)
    (apart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j)
    (away : ∀ i : Site, sitePC s.rip i ≠ stop)
    (canonicalTarget : canonical (findTarget s.rip) = true) :
    ∃ events, Replay s.rip stop s events (enteredFind s.rip (prepared s.rip (afterPush s 6))) := by
  have preserved (j : Nat) (h : j < 6) : ImageLoaded s.rip (afterPush s j).mem :=
    afterPush_image s j (by omega) loaded apart
  have stops (j : Nat) (h : j < 6) : (afterPush s j).rip ≠ stop := by
    exact away ⟨j, by omega⟩
  have first := pushes live 6 (by omega) preserved stops
  have cursor : Cursor s.rip (6 : Site) (afterPush s 6) :=
    ⟨rfl, live, afterPush_image s 6 (by omega) loaded apart⟩
  obtain ⟨t, middle, middleRun, atCall, same, _⟩ := prepare_find cursor away
  subst t
  have last := enter_find atCall (by rw [atCall.here]; exact away 12) canonicalTarget
  exact ⟨_, (first.append middleRun).append last⟩

end Discv5.SessionPut.X86_64
