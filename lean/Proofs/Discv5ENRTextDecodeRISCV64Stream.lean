import Proofs.Discv5ENRTextDecodeRISCV64Round

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def streamHeld (held : Nat) := if held + 6 < 8 then held + 6 else held + 6 - 8
def streamOutput (output : Address) (held : Nat) := if held + 6 < 8 then output else output+1#64

def decodeStreamTrace (base : Address) :
    Address → Address → Nat → List (BitVec 6) → List PublicAccess
  | _, _, _, [] => [pcEvent base 212]
  | input, output, held, digit :: rest =>
      decodeRoundTrace base input output held digit ++
        decodeStreamTrace base (input+1#64) (streamOutput output held) (streamHeld held) rest

noncomputable def streamFinal (p : Placement) (base : Address) :
    Machine → Address → Address → Address → Address → Nat → List (BitVec 6) → Machine
  | s, remaining, _, _, _, _, [] => decodeGuard s base remaining
  | s, remaining, text, acc, output, held, digit :: rest =>
    streamFinal p base (roundResult p s base remaining text acc output held digit)
      (remaining-1#64) (text+1#64) (push acc digit) (streamOutput output held) (streamHeld held) rest

inductive DecodeStreamGrant (p : Placement) (base : Address) :
    Machine → Address → Address → Address → Address → Nat → List (BitVec 6) → Prop where
  | done {s text acc output held} (guard : DecodeGuardGrant p s base 0)
      (pointer : GPR.x20.get s = some output) :
      DecodeStreamGrant p base s 0 text acc output held []
  | next {s remaining text acc output held digit rest}
      (nonempty : remaining ≠ 0#64) (small : held < 8)
      (round : RoundGrant p s base remaining text acc output held digit)
      (more : DecodeStreamGrant p base (roundResult p s base remaining text acc output held digit)
        (remaining-1#64) (text+1#64) (push acc digit) (streamOutput output held) (streamHeld held) rest) :
      DecodeStreamGrant p base s remaining text acc output held (digit :: rest)

theorem decode_stream {p : Placement} {s : Machine} {base remaining text acc output : Address}
    {held : Nat} {digits : List (BitVec 6)}
    (entry : DecodeStreamGrant p base s remaining text acc output held digits) :
    ∃ steps ≤ 27 * digits.length + 1, ∃ final, RunsFor base steps s final ∧
      final.regs.get? .PC = some (base+306#64) ∧
      final.mem = writeDecoded p s.mem output (stream acc held digits) ∧
      GPR.x20.get final = some (output + BitVec.ofNat 64 (stream acc held digits).length) ∧
      final = streamFinal p base s remaining text acc output held digits ∧
      ObservedSteps base s (decodeStreamTrace base text output held digits) final := by
  induction entry with
  | @done state input accumulator pointer bits grant out =>
    have run := decode_guard grant
    have pc := decode_guard_pc state base 0
    have same := decode_guard_mem state base 0
    have keep := decode_guard_keeps state base 0 .x20
    refine ⟨1,by decide,_,.snoc (.done state) run,?_,same,?_,rfl,one_plain 70 grant.cursor.ordinary grant.cursor.pc run rfl⟩
    · simpa only [if_pos rfl] using pc
    · simpa only [stream,List.length_nil,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using keep.trans out
  | @next state rem input accumulator pointer bits digit tail nonempty small round _ ih =>
    obtain ⟨⟨steps,bound,first⟩,_,memory⟩ := decode_round round nonempty small
    obtain ⟨more,bound',final,rest,pc,mem,out,exactFinal,observed⟩ := ih
    refine ⟨steps + more,by simp only [List.length_cons]; omega,final,first.trans rest,pc,?_,?_,exactFinal,(decode_round_observed round nonempty).append observed⟩
    · by_cases few : bits + 6 < 8
      · simp only [stream,few,if_true,streamHeld,streamOutput,writeDecoded] at memory mem ⊢
        rw [memory] at mem
        exact mem
      · simp only [stream,few,if_false,streamHeld,streamOutput,writeDecoded] at memory mem ⊢
        rw [memory] at mem
        exact mem
    · by_cases few : bits + 6 < 8
      · simpa only [stream,few,if_true,streamHeld,streamOutput] using out
      · simp only [stream,few,if_false,streamHeld,streamOutput,List.length_cons] at out ⊢
        have next : pointer + 1#64 + BitVec.ofNat 64 (stream (push accumulator digit) (bits+6-8) tail).length =
            pointer + BitVec.ofNat 64 ((stream (push accumulator digit) (bits+6-8) tail).length+1) := by
          rw [BitVec.add_assoc,show (1#64) = BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add,Nat.add_comm]
        rw [next] at out
        exact out

theorem decode_group_memory {p : Placement} {s : Machine} {base remaining text output : Address}
    {digits : List (BitVec 6)} (entry : DecodeStreamGrant p base s remaining text 0 output 0 digits) :
    ∃ steps ≤ 27 * digits.length + 1, ∃ final, RunsFor base steps s final ∧
      final.regs.get? .PC = some (base+306#64) ∧
      final.mem = writeDecoded p s.mem output (groups digits) ∧
      GPR.x20.get final = some (output + BitVec.ofNat 64 (groups digits).length) ∧
      final = streamFinal p base s remaining text 0 output 0 digits ∧
      ObservedSteps base s (decodeStreamTrace base text output 0 digits) final := by
  have run := decode_stream entry
  rw [stream_groups] at run
  exact run

end Discv5.ENRTextDecode.RISCV64
