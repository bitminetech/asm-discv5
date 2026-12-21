import ImportedProofs.Secp256k1Sign.InitTestEventsARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events restore_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.RecordChange.ARM64 (linear event_cons)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 41000
set_option maxHeartbeats 3500000


def observedBlock (l : LinkLayout) (j : Journey) (b : Block) :=
  decodedEvents (block l b) (j b)

def events (l : LinkLayout) (f : Frame) (back key rc : Address) (b : Block) :=
  let pc := f.base + BitVec.ofNat 64 (offset b)
  match b with
  | .args .stage => prologue f.base (f.sp + 2256)
  | .args .publicKey => linear pc f.sp [[],[]]
  | .args .secret => linear pc f.sp [[],[],[]]
  | .args .decompress => linear pc f.sp [[]]
  | .args .hash => linear pc f.sp [[],[],[],[]]
  | .args .reseed => limitsTrace pc f.sp f.config f.stage
  | .args .identity => identityTrace pc f.sp f.config f.stage
  | .args .publicEntry => linear pc f.sp [[],[],[],[],[]]
  | .args .endpoint => linear pc f.sp [[],[]]
  | .args .build => linear pc f.sp [[]]
  | .args .publish => linear pc f.sp [[],[],[]]
  | .args .clear => linear pc f.sp [[],[]]
  | .call e => [observation pc (f.target l e) f.sp f.sp]
  | .checkKey => keyTrace f.base f.sp key
  | .rejectKey => []
  | .checkBuild => statusTrace f.base f.sp rc
  | .ok => linear pc f.sp [[]]
  | .exit => epilogue pc f.sp back

variable {f : Frame} {p : LeafPlan f} {s t : State} {a : Config}

theorem Located.local_events {b : Block} (h : Located p s a t b) :
    decodedEvents (block p.link b) t =
      events p.link f (s.readReg64 .lr) (keyStatus a) (code a) b := by
  cases b with
  | args e =>
    cases e <;> simp only [Located] at h
    case stage =>
      obtain ⟨rfl,entry⟩ := h
      rw [block,prepare_events t entry.save,events,← entry.matchFrame]
      simp [frame,BitVec.sub_add_cancel]
    case publicKey => rw [block,keyArgs_events,h.pc,h.stack]; rfl
    case secret => rw [block,copyArgs_events,h.pc,h.stack]; rfl
    case decompress => rw [block,decompressArgs_events,h.pc,h.stack]; rfl
    case hash => rw [block,hashArgs_events,h.pc,h.stack]; rfl
    case reseed =>
      obtain ⟨atSite,mem,access⟩ := h
      rw [← atSite.config,← atSite.stage] at mem access
      rw [block,limits_events t mem access,atSite.pc,atSite.stack,atSite.config,atSite.stage]
      rfl
    case identity =>
      obtain ⟨atSite,_,access⟩ := h
      rw [← atSite.config,← atSite.stage] at access
      rw [block,timers_events t access,atSite.pc,atSite.stack,atSite.config,atSite.stage]
      rfl
    case publicEntry => rw [block,publicArgs_events,h.pc,h.stack]; rfl
    case endpoint => rw [block,endpointArgs_events,h.pc,h.stack]; rfl
    case build => rw [block,buildArgs_events,h.pc,h.stack]; rfl
    case publish => rw [block,publishArgs_events,h.pc,h.stack]; rfl
    case clear => rw [block,clearArgs_events,h.pc,h.stack]; rfl
  | call e =>
    simp only [Located] at h
    rw [block,call_events t f p.link e h,h.pc,h.stack]
    rfl
  | checkKey =>
    simp only [Located] at h
    rw [block,key_events t f.base h.1.pc,h.1.stack,h.2]; rfl
  | rejectKey => rfl
  | checkBuild =>
    simp only [Located] at h
    rw [block,status_events t f.base h.1.pc,h.1.stack,h.2]; rfl
  | ok =>
    simp only [Located] at h
    rw [block,ok_events,h.pc,h.stack]; rfl
  | exit =>
    simp only [Located] at h
    have ret := (exit_effect t h.2.2).pc.symm.trans h.2.1.abi.pc
    rw [block,leave_events t h.2.2,ret,h.1.pc,h.1.stack]; rfl

end Discv5.Init.ARM64
