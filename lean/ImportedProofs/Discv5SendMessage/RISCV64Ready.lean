import ImportedProofs.Discv5SendMessage.RISCV64Pass

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

variable {r m : Arm64.Memory}

def encodeStart (p : Placement) (base : Address) (l : Layout) (i : Input) (s : Machine) :=
  let h := outputHeader p base l.scratch.base s
  sendEncode h base l.header.base l.target.base (secretPtr l i) (bodyPtr l i)

private theorem header_keep (p : Placement) (base work : Address) (s : Machine)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) (tmp : reg ≠ .x17)
    (out : reg ≠ .x14) :
    (outputHeader p base work s).regs.get? reg = s.regs.get? reg := by
  unfold outputHeader
  repeat first
    | rw [store_other _ _ _ _ _ _ _ pc next]
    | rw [advance_other _ _ _ _ _ pc tmp next]
    | rw [advance_other _ _ _ _ _ pc out next]

private theorem encoded_arg (p : Placement) (base : Address) (l : Layout) (i : Input) (s : Machine) :
    EncoderArgs (encodeStart p base l i s) (l.encoder (selected i) 0) := by
  unfold EncoderArgs encodeStart sendEncode called
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · exact advance_value _ _ _ _ (by decide)
  · exact advance_value _ _ _ _ (by decide)
  · exact advance_value _ _ _ _ (by decide)
  · exact advance_value _ _ _ _ (by decide)
  · unfold outputHeader
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)

theorem prepare_encode {base stop : Address}
    (v : l.Valid i) (sep : CodeSeparate l code)
    (input : Inputs r l i) (prep : Prepared l i r m) (route : DataSame l m (ramView p s))
    (args : Routed s l i)
    (grant : HeaderAccess p base stop l.output.base s)
    (span : ∀ j < 3, Mapping p (scope l code).protected (l.output.base+BitVec.ofNat 64 (8*j)))
    (pc : s.regs.get? .PC = some (sitePC base 80))
    (work : s.regs.get? .x26 = some l.scratch.base)
    (head : s.regs.get? .x20 = some l.header.base) (dst : s.regs.get? .x9 = some l.target.base)
    (sp : s.regs.get? .x2 = some l.childSP)
    (region : let h := outputHeader p base l.scratch.base s
      ∀ t, Kept h t → t.mem = h.mem → Ready p t base stop)
    (aligned : Sail.BitVec.access (childPC base .encode) 0 = 0#1) :
    let t := encodeStart p base l i s
    BodyReplay base stop s
      (outputHeaderTrace base l.scratch.base ++ encodeTrace base) t ∧
      t.regs.get? .PC = some (childPC base .encode) ∧ link t = sitePC base 93 ∧ stackPointer t = l.childSP ∧
      EncoderArgs t (l.encoder (selected i) 0) ∧ AtEncoder l i r (ramView p t) ∧
      Preserved l code (ramView p s) (ramView p t) := by
  let b := outputHeader p base l.scratch.base s
  have write : HeaderEffect (scope l code).protected (ramView p s) (ramView p b) l.output.base 1304 0 :=
    output_effect (s := s) base l.scratch.base (field_header (off := 6776) v (by decide) code) span
  obtain ⟨first,_,next⟩ := output_header (work := l.scratch.base) grant pc work
  have keep := header_keep p base l.scratch.base s
  obtain ⟨second,_⟩ := send_encode (s := b) region next
    ((keep .x20 (by decide) (by decide) (by decide) (by decide)).trans head)
    ((keep .x9 (by decide) (by decide) (by decide) (by decide)).trans dst)
    ((keep .x23 (by decide) (by decide) (by decide) (by decide)).trans args.1)
    ((keep .x24 (by decide) (by decide) (by decide) (by decide)).trans args.2) aligned
  refine ⟨first.append second,read_put _ _ _,?_,?_,encoded_arg p base l i s,
    to_encoder v sep input prep route write (.refl _ _ _)⟩
  · unfold link encodeStart sendEncode called
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold stackPointer encodeStart sendEncode called
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [keep .x2 (by decide) (by decide) (by decide) (by decide),sp]
    rfl

end Discv5.SendMessage.RISCV64
