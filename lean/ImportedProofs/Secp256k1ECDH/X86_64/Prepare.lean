import ImportedProofs.Secp256k1ECDH.X86_64.Reject

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def captured (s : Cpu) := execute keyStores s
def mulSite (s : Cpu) := execute mulArguments (captured s)
def mulEntry (s : Cpu) := step mulBranch (mulSite s)
def mulEvents (s : Cpu) : List Event :=
  (publicEvents keyStores s ++ publicEvents mulArguments (captured s)) ++
    [((mulSite s).rip, mulBranch, [⟨true, (mulSite s).regs.get .rsp - 8#64, 8⟩])]

structure MulCall (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = mulBase base
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  dest : t.regs.get .r12 = s.regs.get .r12
  source : t.regs.get .rdx = s.regs.get .rsp
  scalar : t.regs.get .rsi = s.regs.get .rsp + 192#64
  output : t.regs.get .rdi = s.regs.get .rsp + 96#64
  memory : t.mem = (keyed s).writeSize .q (s.regs.get .rsp - 8#64) (base + 0xc0#64)
  live : t.ms = none

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem prepare_replay {base : Val} {s : Cpu} {a : Authority} (pc : s.rip = base + 0x8a#64)
    (live : s.ms = none) (image : loaded instructions base s) (code : CodeAuthority instructions base a)
    (safe : canonical (mulBase base) = true) (grants : DataGrants a keyStores s)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (familyAt base) a s (mulEvents s) (mulEntry s) ∧
      (mulEvents s).length = 8 ∧ MulCall base s (mulEntry s) := by
  have stored : captured s = _ := store_key s live
  have storedLive : (captured s).ms = none := by rw [stored]; exact live
  have entered := (wrapper_fragment_traced preparations_checked.1 pc image code grants storedLive).1
  have argsPc : (captured s).rip = base + 0xaa#64 := by rw [stored]; simp [pc, BitVec.add_assoc]
  have argsData : DataGrants a mulArguments (captured s) :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  obtain ⟨args, peer⟩ := mul_arguments (captured s) storedLive
  have siteLive := args.live.trans storedLive
  have staged := (wrapper_fragment_traced preparations_checked.2.1 argsPc
    (entered.keeps_code code image) code argsData siteLive).1
  have prepared := entered.append staged
  have target : (mulSite s).rip = base + BitVec.ofNat 64 mulCall := by
    rw [show (mulSite s).rip = _ from args.pc, argsPc, BitVec.add_assoc]; rfl
  have sp : (mulSite s).regs.get .rsp = s.regs.get .rsp := by rw [mulSite, args.stack, stored]
  have jump := call_replay target (prepared.keeps_code code image) code siteLive
    (by decide) (by decide) call_decoding.2.1 (by rw [sp]; exact slot)
  refine ⟨prepared.append jump, rfl, ?_⟩
  rw [mulEntry, mul_branch _ _ target siteLive safe]
  have mem : (mulSite s).mem = keyed s := by rw [mulSite, args.memory, stored]
  have dest : (mulSite s).regs.get .r12 = s.regs.get .r12 := by rw [mulSite, args.output, stored]
  have input : (mulSite s).regs.get .rdx = s.regs.get .rsp := by rw [mulSite, peer, stored]
  have key : (mulSite s).regs.get .rsi = s.regs.get .rsp + 192#64 := by rw [mulSite, args.input, stored]
  have point : (mulSite s).regs.get .rdi = s.regs.get .rsp + 96#64 := by rw [mulSite, args.dst, stored]
  have running : (mulSite s).ms = none := siteLive
  constructor <;> simp (config := {decide := true}) [sp, mem, dest, input, key, point, running, Regs.get_set_ne]

end Discv5.Imported.Secp256k1ECDH.X86_64
