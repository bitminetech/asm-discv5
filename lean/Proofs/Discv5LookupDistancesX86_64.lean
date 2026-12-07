import Models.Discv5LookupDistancesX86_64

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline

theorem decoded_at (i : Fin 44) : decode (image.drop offsets[i.val]!) = some instructions[i.val]! := by
  have checked : ∀ i : Fin 44, decode (image.drop offsets[i.val]!) = some instructions[i.val]! := by
    decide +kernel
  exact checked i

theorem call_target (base : Address) : base + 14#64 + 5#64 + (-11459#64) = calleeAddress base := by
  rw [calleeAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem Replay.append {base stop : Address} {s m t : Cpu} {head tail : List Access}
    (first : Replay base stop s head m) (rest : Replay base stop m tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next live inside fetched _ ih => exact .next live inside fetched (ih rest)

set_option maxRecDepth 5000 in
theorem fetch_at {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem) (i : Fin 44)
    (location : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) : fetch base s = some instructions[i.val]! := by
  have bounds : ∀ i : Fin 44, offsets[i.val]! < image.length ∧ offsets[i.val]! ∈ offsets := by
    decide +kernel
  obtain ⟨within, member⟩ := bounds i
  have off : (s.rip - base).toNat = offsets[i.val]! := by
    rw [location, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have extent : image.length < 2^64 := by change 127 < 2^64; decide
    exact Nat.mod_eq_of_lt (by omega)
  change memoryImage base s.mem = image at loaded
  simp only [fetch, off, if_pos within, if_pos member, loaded, decoded_at]

def scalarStart (distance : Nat) : Cpu :=
  { rip := 19, regs := {rax := BitVec.ofNat 64 distance} }

/-- Execute the loaded arithmetic body at relative addresses in the native
instruction model. This bounded calculation records the visited byte offsets. -/
def scalarRun : Nat → Cpu → Option (Cpu × List Nat)
  | 0, _ => none
  | fuel + 1, s =>
    if s.rip = 112 then some (s, []) else
    let pc := s.rip.toNat
    if 19 ≤ pc && pc < 112 && offsets.contains pc then
      match decode (image.drop pc) with
      | some instruction => (scalarRun fuel (step instruction s)).map fun (result, trace) => (result, pc :: trace)
      | none => none
    else none

def output (s : Cpu) : Address × Address := (s.regs.rax, s.regs.rdx)

def scalarResult (distance : Nat) : Option (Address × Address) :=
  (scalarRun 48 (scalarStart distance)).map fun (s, _) => output s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem scalar_result_finite (distance : Fin 257) :
    scalarResult distance.val =
      some (pack (distances distance.val), BitVec.ofNat 64 (distances distance.val).length) := by
  have checked : ∀ d : Fin 257,
      scalarResult d.val = some (pack (distances d.val), BitVec.ofNat 64 (distances d.val).length) := by
    decide +kernel
  exact checked distance

end Discv5.LookupDistances.X86_64
