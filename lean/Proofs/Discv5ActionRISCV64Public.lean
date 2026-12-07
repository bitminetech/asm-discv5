import Proofs.Discv5ActionRISCV64Run
import Proofs.Discv5ZeroRISCV64Trace

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access stack stackPointer slotAddress pushState push_sp)

set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

theorem public_push {p q : Placement} {s u : Machine} (base : Address)
    (stackEq : stackPointer s = stackPointer u) (n : Nat) (fit : n ≤ 13) :
    pushTrace p s base n = pushTrace q u base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have index : n + 1 < 49 := by omega
    rw [pushTrace, pushTrace, dif_pos index, dif_pos index, ih (by omega)]
    let i : SiteIndex := ⟨n+1,index⟩
    obtain ⟨_, _, op⟩ := spill_opcode n (by omega) i rfl
    have eq : (stack s).base = (stack u).base := by simp only [stack, stackEq]
    have addresses : effectiveAddress (pushState p s base n) (siteAt i) =
        effectiveAddress (pushState q u base n) (siteAt i) := by
      unfold effectiveAddress
      rw [op]
      change ((pushState p s base n).regs.get? .x2).getD 0 + _ =
        ((pushState q u base n).regs.get? .x2).getD 0 + _
      rw [push_sp, push_sp, eq]
    rw [observed, observed, addresses]

theorem public_return {s u : Machine} (base : Address) (stackEq : stackPointer s = stackPointer u) :
    returnTrace s base = returnTrace u base := by
  have addr (i : Nat) : slotAddress s i = slotAddress u i := by simp only [slotAddress, stack, stackEq]
  simp only [returnTrace, restoreTrace, addr]

theorem canonical_public {p q : Placement} {s u : Machine} {base : Address} (pub : SamePublic p q s u) :
    canonicalTrace p s base = canonicalTrace q u base := by
  obtain ⟨sp, _, ctx, storage, cap, count, bytes⟩ := pub
  have room : available p s = available q u := by simp only [available, cap, count]
  have reserved : output p s = output q u := by simp only [output, storage, count]
  have pushes : pushTrace p s base 13 = pushTrace q u base 13 := public_push base sp 13 (by decide)
  have first : firstTrace p s base = firstTrace q u base := by
    simp only [firstTrace, pushes, headerTrace, ctx, countField, storage]
  have body : reserveTrace p s base = reserveTrace q u base := by simp only [reserveTrace, countField, storage]
  have writes : emitTrace p s base = emitTrace q u base := by simp only [emitTrace, reserved]
  have child : childTrace p s base = childTrace q u base := by simp only [childTrace, reserved, bytes]
  have last := public_return base sp
  by_cases fits : size s ≤ available p s
  · have also : size u ≤ available q u := by rwa [bytes, room] at fits
    simp only [canonicalTrace, if_pos fits, if_pos also, first, body, writes, child, last]
  · have also : ¬ size u ≤ available q u := by rwa [bytes, room] at fits
    simp only [canonicalTrace, if_neg fits, if_neg also, first, last]

def resultPointer (p : Placement) (s : Machine) : Address :=
  if size s ≤ available p s then output p s else 0

theorem pointer_public {p q : Placement} {s u : Machine} (pub : SamePublic p q s u) :
    resultPointer p s = resultPointer q u := by
  obtain ⟨_, _, _, storage, cap, count, bytes⟩ := pub
  simp only [resultPointer, available, output, storage, cap, count, bytes]

theorem push_length (p : Placement) (s : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    (pushTrace p s base n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have index : n + 1 < 49 := by omega
    rw [pushTrace, dif_pos index, List.length_append, ih (by omega)]
    rfl

theorem trace_length (p : Placement) (s : Machine) (base : Address) :
    (canonicalTrace p s base).length ≤ 51 + 5 * size s := by
  have endLength : (returnTrace s base).length = 15 := by
    simp [returnTrace, restoreTrace, List.length_finRange]
  have firstLength : (firstTrace p s base).length = 24 := by
    simp only [firstTrace, List.length_append, push_length p s base 13 (by decide)]
    rfl
  by_cases fits : size s ≤ available p s
  · simp only [canonicalTrace, if_pos fits, Transcript.length, Transcript.body, Transcript.child,
      List.length_append, firstLength, endLength]
    have child := Discv5.Zero.RISCV64.trace_length (target base) (output p s) (size s)
    change (24 + 7 + (3 + 15)) + (childTrace p s base).length ≤ 51 + 5 * size s
    unfold childTrace
    rw [child]
    omega
  · simp only [canonicalTrace, if_neg fits, Transcript.length, Transcript.body, Transcript.child,
      List.length_append, firstLength, endLength, List.length_nil]
    omega

end Discv5.Action.RISCV64
