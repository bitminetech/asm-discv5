import ImportedProofs.Discv5PacketEncode.X86_64HeaderCost
import ImportedProofs.Discv5PacketEncode.X86_64Contract

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


/-- Instruction stream paired with its fetched address. -/
def fetches (ops : LocalTrace) : List (Address × Instr) :=
  ops.map (fun e => (e.1.rip,e.2))

theorem fetches_append (xs ys : LocalTrace) :
    fetches (xs ++ ys) = fetches xs ++ fetches ys :=
  List.map_append

variable {i' : Input} {a' : Authdata} {t u v : Cpu}

theorem HeaderBlock.fetches_eq {j e d}
    (one : HeaderBlock base p calls g l f i a text j s e t)
    (two : HeaderBlock base p calls g l f i' a' text j u d v) :
    fetches e.localOps = fetches d.localOps := by
  obtain ⟨_,left⟩ := one.start
  obtain ⟨_,right⟩ := two.start
  have place := left.pc.pc.trans right.pc.pc.symm
  have live := left.pc.live
  have live' := right.pc.live
  cases s; cases u; dsimp only at place live live'; cases place; cases live; cases live'
  cases one.plan with
  | field first _ =>
    cases first <;> cases two.plan with
    | field second _ => cases second; rfl
  | _ =>
    cases two.plan with
    | field second _ => cases second
    | _ => rfl

theorem header_fetches {ps es ds}
    (left : HeaderRun (HeaderBlock base p calls g l f i a text) ps s es t)
    (right : HeaderRun (HeaderBlock base p calls g l f i' a' text) ps u ds v) :
    es.map (fun b => fetches b.localOps) = ds.map (fun b => fetches b.localOps) := by
  induction left generalizing u ds v with
  | done => cases right; rfl
  | step h _ ih =>
    cases right with
    | step k rest =>
      exact congrArg₂ List.cons (h.fetches_eq k) (ih rest)

end Discv5.PacketEncode.X86_64
